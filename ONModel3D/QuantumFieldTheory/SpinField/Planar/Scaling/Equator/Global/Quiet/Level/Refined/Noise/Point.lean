module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mixed finite difference of exponentials. The two small
parameters are the size of the removed source and the width
of the angular mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t σ d e w x y u v : ℝ} {X Y U V : Ω → ℝ}

theorem difference (hx : x ≤ w) (hy : y ≤ w) :
    |exp x - exp y| ≤ |x-y| * exp w := by
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub,abs_sub_comm]
    exact (Tame.exp_difference y x).trans
      (mul_le_mul (le_abs_self _) (exp_le_exp.mpr hy) (exp_pos _).le (abs_nonneg _))
  exact (Tame.exp_difference x y).trans
    (mul_le_mul (le_abs_self _) (exp_le_exp.mpr hx) (exp_pos _).le (abs_nonneg _))

theorem bounded (hs : 0 < s) (ht : 0 < t) (hw : 0 ≤ w)
    (hv : v ≤ w) (hy : y ≤ w) (hd : x-y ≤ w) (he : u-v ≤ w)
    (h₁ : |x-y| ≤ s*w) (h₂ : |y-v| ≤ t*w) (h₃ : |(x-y)-(u-v)| ≤ s*t*w) :
    |(exp x-exp y)-(exp u-exp v)| ≤ 2*(s*t)*exp (4*w) := by
  have hl : w ≤ exp w := by linarith only [add_one_le_exp w]
  have h (a b r : ℝ) (hr : 0 < r) (ha : a ≤ w) (hb : b ≤ w) (hab : |a-b| ≤ r*w) :
      |exp a - exp b| ≤ r * exp (2*w) := by
    rw [two_mul,exp_add,← mul_assoc]
    exact (difference ha hb).trans (mul_le_mul_of_nonneg_right
      (hab.trans (mul_le_mul_of_nonneg_left hl hr.le)) (exp_pos _).le)
  have ha := h y v t ht hy hv h₂
  have hb := h (x-y) 0 s hs hd hw (by rwa [sub_zero])
  have hc := h (x-y) (u-v) (s*t) (mul_pos hs ht) hd he h₃
  have hh : |exp v| ≤ exp (2*w) := by
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [hv,hw]
  have hid : (exp x-exp y)-(exp u-exp v) =
      (exp y-exp v)*(exp (x-y)-exp 0) + exp v*(exp (x-y)-exp (u-v)) := by
    rw [exp_sub,exp_sub,exp_zero]
    field_simp
    ring
  rw [hid]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity))
    (mul_le_mul hh hc (abs_nonneg _) (exp_pos _).le)).trans_eq ?_
  rw [show 4*w = 2*w+2*w by ring,exp_add]
  ring

def size (s t x y u v : ℝ) := (|v| + |x-y|/s) + (|y-v|/t + |(x-y)-(u-v)|/(s*t))

theorem mixed (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (x y u v : ℝ) :
    ((exp x-exp y)-(exp u-exp v))^2 ≤ (2*(s*t))^2*exp (8*|size s t x y u v|) := by
  let w := size s t x y u v
  have h₀ := abs_nonneg v
  have h₁ : 0 ≤ |x-y|/s := by positivity
  have h₂ : 0 ≤ |y-v|/t := by positivity
  have h₃ : 0 ≤ |(x-y)-(u-v)|/(s*t) := by positivity
  have h₄ : |x-y| ≤ |x-y|/s := (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (abs_nonneg _) hs')
  have h₅ : |y-v| ≤ |y-v|/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (abs_nonneg _) ht')
  have h₆ : |(x-y)-(u-v)| ≤ |(x-y)-(u-v)|/(s*t) := (le_div_iff₀ (mul_pos hs ht)).mpr
    (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left ht.le hs').trans ht'))
  have hw : 0 ≤ w := add_nonneg (add_nonneg h₀ h₁) (add_nonneg h₂ h₃)
  have hd := le_abs_self (x-y)
  have hv := le_abs_self v
  have he := bounded (x := x) (y := y) (u := u) (v := v) hs ht hw
    (by unfold w size; linarith only [hv,h₁,h₂,h₃])
    (by unfold w size; linarith only [hv,h₁,h₃,h₅,le_abs_self (y-v)])
    (by unfold w size; linarith only [hd,h₄,h₀,h₂,h₃])
    (by unfold w size; linarith only [hd,h₄,h₀,h₂,h₆,neg_le_abs ((x-y)-(u-v))])
    ((div_le_iff₀' hs).mp (by unfold w size; linarith only [h₀,h₂,h₃]))
    ((div_le_iff₀' ht).mp (by unfold w size; linarith only [h₀,h₁,h₃]))
    ((div_le_iff₀' (mul_pos hs ht)).mp (by unfold w size; linarith only [h₀,h₁,h₂]))
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,sq (exp _),← exp_add,show 4*w+4*w = 8*w by ring] at hh
  rwa [abs_of_nonneg hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise
