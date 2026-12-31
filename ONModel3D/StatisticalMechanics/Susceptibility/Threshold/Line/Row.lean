module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Orthogonal removal on a decreasing family of exterior observations.
The coefficient is recomputed at each scale, but a residual used at an
earlier scale retains its terminal coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open scoped InnerProductSpace

/-- One lattice spacing. In the application `U` is the centered reference
dipole and `P k` conditions on the exterior of the ball at scale `k`. -/
structure Row (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : E
  P : ℕ → E →L[ℝ] E
  tower : ∀ {l k : ℕ}, l ≤ k → ∀ x, P k (P l x) = P k x
  contract : ∀ k x, ‖P k x‖ ≤ ‖x‖
  symmetric : ∀ k x y, ⟪P k x,y⟫_ℝ = ⟪x,P k y⟫_ℝ

namespace Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ofSubmodule (U : E) (F : ℕ → Submodule ℝ E) [∀ k, (F k).HasOrthogonalProjection]
    (hF : Antitone F) : Row E where
  U := U
  P k := (F k).starProjection
  tower h x := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (hF h)) x
  contract k := (F k).norm_starProjection_apply_le
  symmetric k := (F k).inner_starProjection_left_eq_right

variable (r : Row E) (V : E) {k l : ℕ}

def D (k : ℕ) := ‖r.P k r.U‖
def coeff (k : ℕ) := ⟪r.P k V,r.P k r.U⟫_ℝ / r.D k ^ 2
def residual (k : ℕ) := V - r.coeff V k • r.U
def error (k : ℕ) := ‖r.P k (r.residual V k)‖ / r.D k
def scaled (k : ℕ) := (r.D k * r.error V k)⁻¹ • r.residual V k

theorem error_nonneg (k : ℕ) : 0 ≤ r.error V k :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem norm_residual (h : 0 < r.D k) :
    ‖r.P k (r.residual V k)‖ = r.D k * r.error V k :=
  (mul_div_cancel₀ _ h.ne').symm

theorem perpendicular (h : 0 < r.D k) :
    ⟪r.P k (r.residual V k),r.P k r.U⟫_ℝ = 0 := by
  rw [residual, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, coeff]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')).symm

theorem scaled_unit (h : 0 < r.D k) (he : 0 < r.error V k) :
    ‖r.P k (r.scaled V k)‖ = 1 ∧ ⟪r.P k (r.scaled V k),r.P k r.U⟫_ℝ = 0 := by
  rw [scaled, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_residual r V h, inv_mul_cancel₀ (by positivity), real_inner_smul_left,
    perpendicular r V h, mul_zero]
  exact ⟨rfl,rfl⟩

theorem coeff_le (h : 0 < r.D k) : |r.coeff V k| * r.D k ≤ ‖r.P k V‖ := by
  have h₁ := abs_real_inner_le_norm (r.P k V) (r.P k r.U)
  rw [coeff, abs_div, abs_of_pos (sq_pos_of_pos h), sq, ← div_div, div_mul_cancel₀ _ h.ne']
  exact (div_le_iff₀ h).mpr h₁

theorem crude (h : 0 < r.D k) :
    r.D k * r.error V k ≤ 2 * ‖V‖ := by
  rw [← norm_residual r V h, residual, map_sub, map_smul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (add_le_add le_rfl (r.coeff_le V h)).trans
    ((two_mul _).symm.trans_le (mul_le_mul_of_nonneg_left (r.contract k V) zero_le_two))

theorem change_le (hl : 0 < r.D l) (hk : 0 < r.D k) (hlk : l ≤ k) :
    |r.coeff V k - r.coeff V l| * r.D k ≤ r.D l * r.error V l := by
  have he : r.coeff (r.residual V l) k = r.coeff V k - r.coeff V l := by
    rw [coeff, residual, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← D, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hk.ne')]
    rfl
  rw [← he, ← norm_residual r V hl]
  refine (r.coeff_le _ hk).trans ?_
  rw [← r.tower hlk]
  exact r.contract k _

theorem compare (hl : 0 < r.D l) (k : ℕ) :
    ‖r.P l (r.residual V k)‖ ≤ (r.error V l + |r.coeff V k - r.coeff V l|) * r.D l := by
  have he : r.residual V k = r.residual V l - (r.coeff V k - r.coeff V l) • r.U := by
    rw [residual, residual, sub_smul]
    abel
  rw [he, map_sub, map_smul]
  refine (norm_sub_le ..).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, norm_residual r V hl, add_mul, mul_comm (r.D l)]
  rfl

theorem projection_le (hk : 0 < r.D k) :
    ‖r.P k V‖ ≤ (r.error V k + |r.coeff V k|) * r.D k := by
  have he : r.P k V = r.P k (r.residual V k) + r.coeff V k • r.P k r.U := by
    rw [residual, map_sub, map_smul, sub_add_cancel]
  rw [he]
  refine (norm_add_le ..).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, norm_residual r V hk, add_mul, mul_comm (r.D k)]
  rfl

end Row

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
