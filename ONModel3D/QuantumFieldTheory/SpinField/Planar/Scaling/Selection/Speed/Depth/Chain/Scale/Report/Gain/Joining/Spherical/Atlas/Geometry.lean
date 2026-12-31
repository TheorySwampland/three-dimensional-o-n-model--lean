module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Uniform chord estimates for the radial projection and its
inverse on the boundary of the four-cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

theorem component_dist (p q : Space) (i : Fin 4) : |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (p-q) i

theorem norm_le {p : Space} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i| ≤ r) :
    ‖p‖ ≤ 2*r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sq]
  have h₂ (i : Fin 4) : p i^2 ≤ r^2 := sq_le_sq.mpr ((h i).trans (le_abs_self _))
  linarith only [h₂ 0,h₂ 1,h₂ 2,h₂ 3]

theorem dist_le {p q : Space} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i - q i| ≤ r) :
    dist p q ≤ 2*r := by
  rw [dist_eq_norm]
  exact norm_le hr h

theorem radial_reduce {p q : Space} {a b : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dist p q ≤ 2 * dist (a • p) (b • q) := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hh := abs_norm_sub_norm_le (a • p) (b • q)
  rw [norm_smul,norm_smul,hp,hq,Real.norm_of_nonneg ha',Real.norm_of_nonneg hb',
    mul_one,mul_one,← dist_eq_norm] at hh
  have ht := dist_triangle (a • p) (b • q) (a • q)
  rw [dist_smul₀,Real.norm_of_nonneg ha',dist_eq_norm (b • q),← sub_smul,
    norm_smul,Real.norm_eq_abs,hq,mul_one,abs_sub_comm b] at ht
  linarith only [hh,ht,le_mul_of_one_le_left (dist_nonneg (x:=p) (y:=q)) ha]

namespace Cell

variable {m n : ℕ}

theorem upper (u : Cell n) : ‖pivot u‖ ≤ 2 :=
  (norm_le zero_le_one (bound u)).trans_eq (mul_one _)

theorem reduce (u : Cell n) (v : Cell m) :
    dist (center u) (center v) ≤ 2 * dist (pivot u) (pivot v) := by
  have h := radial_reduce (center_norm u) (center_norm v) (lower u) (lower v)
  rwa [restore,restore] at h

theorem inv_len (u : Cell n) (v : Cell m) :
    ‖pivot u‖⁻¹ - ‖pivot v‖⁻¹ ≤ dist (center u) (center v) := by
  have hh := (abs_sub_abs_le_abs_sub (center u u.1) (center v u.1)).trans
    (component_dist _ _ _)
  have hc (w : Cell m) : |center w u.1| ≤ ‖pivot w‖⁻¹ := by
    change |‖pivot w‖⁻¹ * pivot w u.1| ≤ _
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (bound w _)
  have hd : |center u u.1| = ‖pivot u‖⁻¹ := by
    change |‖pivot u‖⁻¹ * pivot u u.1| = _
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),fixed_abs,mul_one]
  exact (sub_le_sub hd.ge (hc v)).trans hh

theorem inverse (u : Cell n) (v : Cell m) :
    dist (pivot u) (pivot v) ≤ 8 * dist (center u) (center v) := by
  have h : |‖pivot u‖⁻¹ - ‖pivot v‖⁻¹| ≤ dist (center u) (center v) :=
    abs_sub_le_iff.mpr ⟨inv_len u v,by rw [dist_comm]; exact inv_len v u⟩
  have hu := pivot_pos u
  have hv := pivot_pos v
  have h₁ : |‖pivot u‖ - ‖pivot v‖| ≤ 4 * dist (center u) (center v) := by
    have he : ‖pivot u‖ - ‖pivot v‖ = ‖pivot u‖ * ‖pivot v‖ *
        (‖pivot v‖⁻¹ - ‖pivot u‖⁻¹) := by field_simp
    rw [he,abs_mul,abs_of_pos (mul_pos hu hv),abs_sub_comm]
    exact mul_le_mul ((mul_le_mul (upper u) (upper v) hv.le zero_le_two).trans_eq
      (by norm_num : (2:ℝ)*2 = 4)) h (abs_nonneg _) (by norm_num)
  have ht := dist_triangle (‖pivot u‖ • center u) (‖pivot u‖ • center v) (‖pivot v‖ • center v)
  rw [dist_smul₀,Real.norm_of_nonneg (norm_nonneg _),dist_eq_norm (‖pivot u‖ • center v),
    ← sub_smul,norm_smul,center_norm,Real.norm_eq_abs,mul_one,restore,restore] at ht
  have h₂ := mul_le_mul_of_nonneg_right (upper u) (show 0 ≤ dist (center u) (center v) from dist_nonneg)
  linarith only [h₁,h₂,ht,show 0 ≤ dist (center u) (center v) from dist_nonneg]

theorem pivot_apart (u v : Cell n) (h : u ≠ v) : gap n ≤ dist (pivot u) (pivot v) := by
  by_cases he : u.1 = v.1
  · rcases u with ⟨a,b,x⟩
    rcases v with ⟨a',b',x'⟩
    change a = a' at he
    subst a'
    by_cases hb : b = b'
    · subst b'
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x ≠ x' by rintro rfl; exact h rfl)
      refine le_trans ?_ (component_dist _ _ (a.succAbove i))
      rw [free,free]
      exact tick_gap hi
    refine le_trans ?_ (component_dist _ _ a)
    have hn : 0 < n := by have := (x 0).isLt; omega
    refine (gap_le hn).trans ?_
    rw [fixed,fixed]
    cases b <;> cases b' <;> simp_all <;> norm_num
  have hh := (abs_sub_abs_le_abs_sub (pivot u u.1) (pivot v u.1)).trans (component_dist _ _ _)
  rw [fixed_abs] at hh
  linarith only [hh,free_le v he]

theorem separate (u v : Cell n) (h : u ≠ v) :
    gap n / 8 ≤ dist (center u) (center v) :=
  (div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr ((pivot_apart u v h).trans (inverse u v))

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
