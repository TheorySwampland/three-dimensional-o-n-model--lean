module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign of the tangent coordinate selects a larger
supporting cap on the boundary. The comparison only needs to be
exact when one defining function is nonpositive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Biarc
open scoped RealInnerProductSpace

variable {a b c s t n d : ℝ}

theorem promote (hc : c ∈ Set.Icc (1/2:ℝ) 1) (hs : 1-c ≤ s)
    (hd : 40*d ≤ |n|+|t|) (ha : |a| ≤ 3*d) (ht : 0 ≤ t) :
    n ≤ c*n+s*t ∨ a < c*n+s*t := by
  have hp : 0 ≤ s := by linarith only [hc.2,hs]
  rcases le_total n t with he|he
  · left
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hc.2),
      mul_le_mul_of_nonneg_right hs ht]
  have hn := ht.trans he
  rw [abs_of_nonneg ht,abs_of_nonneg hn] at hd
  by_cases h : n = 0
  · left
    rw [h,mul_zero,zero_add]
    exact mul_nonneg hp ht
  right
  linarith only [mul_le_mul_of_nonneg_right hc.1 hn,mul_nonneg hp ht,hd,he,
    le_abs_self a,ha,lt_of_le_of_ne hn (Ne.symm h)]

theorem zone (f : Frame) {y : Space} (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100) :
    40*(1-⟪f.base,y⟫) ≤ |⟪f.normal,y⟫| + |⟪f.tangent,y⟫| := by
  obtain ⟨hl,hu⟩ := chord_bound f.norm_base hy hr
  have hh := f.coordinates y
  rw [real_inner_self_eq_norm_sq,hy] at hh
  apply (sq_le_sq₀ (by positivity : 0 ≤ 40*(1-⟪f.base,y⟫))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [add_sq,sq_abs,sq_abs]
  linarith only [hh,mul_le_mul_of_nonneg_left hu hl,hl,
    mul_nonneg (abs_nonneg ⟪f.normal,y⟫) (abs_nonneg ⟪f.tangent,y⟫)]

theorem signs (hc : c ∈ Set.Icc (1/2:ℝ) 1) (hs : 1-c ≤ s)
    (hd : 40*d ≤ |n|+|t|) (ha : |a| ≤ 3*d) (hb : b = c*n+s*t)
    (he : (if t < 0 then a-b else a-n) < 0) : a-n < 0 ∧ a-b < 0 := by
  split at he
  next ht =>
    have hi := promote (n := -n) (t := -t) (a := -a) hc hs
      (by rwa [abs_neg,abs_neg]) (by rwa [abs_neg]) (neg_nonneg.mpr ht.le)
    rcases hi with hi|hi <;> exact ⟨by linarith only [hi,hb,he],he⟩
  next ht =>
    have hi := promote hc hs hd ha (le_of_not_gt ht)
    rcases hi with hi|hi <;> exact ⟨he,by linarith only [hi,hb,he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
