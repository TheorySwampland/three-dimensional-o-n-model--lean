module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR
import Mathlib.Tactic

/-! Removing a fixed patch changes the quadratic tilt by at most twice its relative volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {Λ : Finset Site}

def part (B : Finset T) (σ : PeriodicConfig N T) : SpinSpace N :=
  (Fintype.card T : ℝ)⁻¹ • ∑ x ∈ B, (σ x).val

omit [AddCommGroup T] in
theorem continuous_part (N : ℕ+) (B : Finset T) :
    Continuous (part (N := N) B) := by
  unfold part
  fun_prop

theorem part_le (B : Finset T) (σ : PeriodicConfig N T) :
    ‖part B σ‖ ≤ (B.card : ℝ) / Fintype.card T := by
  rw [part, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp

theorem part_le_one (B : Finset T) (σ : PeriodicConfig N T) : ‖part B σ‖ ≤ 1 :=
  (part_le B σ).trans (div_le_one_of_le₀ (by exact_mod_cast card_le_univ B) (by positivity))

theorem square_distance (x y : SpinSpace N) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖^2 - ‖y‖^2| ≤ 2 * ‖x - y‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) zero_le_two

open scoped Classical in
def outside (p : Site →+ T) (Λ : Finset Site) (s : ℝ) (σ : PeriodicConfig N T) :=
  s * ‖part (univ \ Λ.image p) σ‖^2

theorem continuous_outside (N : ℕ+) (p : Site →+ T) (Λ : Finset Site) (s : ℝ) :
    Continuous (outside (N := N) p Λ s) :=
  ((continuous_part N _).norm.pow 2).const_mul _

theorem outside_bound (p : Site →+ T) (Λ : Finset Site) (s : ℝ) (σ : PeriodicConfig N T) :
    |outside p Λ s σ - source s σ| ≤ |s| / Fintype.card T * (2 * Λ.card) := by
  classical
  let B := Λ.image p
  have he : torusMean σ - part (univ \ B) σ = part B σ := by
    rw [torusMean, part, part, ← smul_sub, ← sum_sdiff (subset_univ B), add_sub_cancel_left]
  rw [outside, source, ← mul_sub, abs_mul, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (square_distance _ _ (mean_bound σ)
    (part_le_one (univ \ B) σ)) (abs_nonneg s)).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (part_le B σ)
    zero_le_two) (abs_nonneg s)).trans ?_
  rw [show |s| * (2 * ((B.card : ℝ) / Fintype.card T)) =
    |s| / Fintype.card T * (2 * B.card) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr card_image_le) zero_le_two) (by positivity)

theorem outside_overwrite (s : ℝ) (hi : Set.InjOn p (Λ : Set Site))
    (σ : PeriodicConfig N T) (η : Pattern N Λ) :
    outside p Λ s (overwrite (patchEmbedding p Λ hi) σ η) = outside p Λ s σ := by
  classical
  unfold outside part
  congr 4
  apply Finset.sum_congr rfl
  intro t ht
  have hm : t ∉ Set.range (patchEmbedding p Λ hi) := by
    rintro ⟨x,hx⟩
    exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨x.val,x.property,hx⟩)
  rw [overwrite_outside _ _ _ hm]

theorem exp_error {x t : ℝ} (hx : |x| ≤ t) : |1 - Real.exp x| ≤ Real.exp t - 1 := by
  have h := Real.exp_le_exp.mpr ((le_abs_self _).trans hx)
  rw [abs_le]
  constructor
  · linarith
  · linarith [(abs_le.mp hx).1, Real.add_one_le_exp x, Real.add_one_le_exp t]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
