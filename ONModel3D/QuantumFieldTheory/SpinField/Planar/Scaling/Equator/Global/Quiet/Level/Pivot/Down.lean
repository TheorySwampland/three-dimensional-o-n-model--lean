module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translating downwards crosses the entire short piece of
the supporting circle. This also identifies its open complement
locally without choosing a radius away from a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric
open Strong.Hinge (arc)

variable {a t s : ℝ} {z : ℂ}

def down (z : ℂ) (s : ℝ) := z + s • (-Complex.I)

theorem down_re (z : ℂ) (s : ℝ) : (down z s).re = z.re := by
  simp [down]

theorem down_im (z : ℂ) (s : ℝ) : (down z s).im = z.im - s := by
  simp [down,sub_eq_add_neg]

theorem down_step (z : ℂ) (hs : 0 ≤ s) : dist z (down z s) = s := by
  rw [down,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,norm_neg,Complex.norm_I,
    mul_one,Real.norm_of_nonneg hs]

theorem down_norm (z : ℂ) (hs : 0 ≤ s) : ‖down z s‖ ≤ ‖z‖ + s := by
  have h := dist_triangle 0 z (down z s)
  rwa [dist_zero_left,dist_zero_left,down_step _ hs] at h

theorem down_sq (z : ℂ) (s : ℝ) :
    ‖down z s‖^2 = ‖z‖^2 + s*(s-2*z.im) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,down_re,down_im]
  ring

theorem down_level (a t s : ℝ) (z : ℂ) :
    level a t (down z s) = level a t z + s*(cos t + a*(s-2*z.im)/2) := by
  rw [level,level,down_sq,spin_im,spin_im,down_re,down_im,cos_neg]
  ring

theorem down_cross (ha : |a| ≤ 11) (ht : t ∈ short)
    (hz : ‖z‖ ≤ 1/100) (hl : 0 ≤ level a t z) (hs : s ∈ Ioc (0:ℝ) (1/100)) :
    down z s ∈ arc (axis t) a := by
  have he : |s-2*z.im| ≤ 3/100 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
    exact abs_le.mpr ⟨by linarith only [hs.1,h₂],by linarith only [hs.2,h₁]⟩
  have hm := mul_le_mul ha he (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hc : 0 < cos t + a*(s-2*z.im)/2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := t),pow_le_pow_left₀ ht.1 ht.2 2,(abs_le.mp hm).1]
  rw [lower_iff,down_level]
  exact add_pos_of_nonneg_of_pos hl (mul_pos hs.1 hc)

theorem near_complement (ha : |a| ≤ 11) (ht : t ∈ short)
    (hz : ‖z‖ ≤ 1/100) (h : z ∉ closure (arc (axis t) a)) : z ∈ arc (axis (t+π)) (-a) := by
  rw [upper_iff]
  by_contra! he
  apply h
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let s := min (ε/2) (1/100)
  have hs : s ∈ Ioc (0:ℝ) (1/100) :=
    ⟨lt_min (half_pos hε) (by norm_num),min_le_right _ _⟩
  exact ⟨down z s,down_cross ha ht hz he hs,
    (down_step _ hs.1.le).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
