module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact radial increments of the stabilized denominator. The
weighted quadratic form cancels in the numerator of a divided
difference, leaving the square of the regularization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

variable {a b d e h t r y M : ℝ}

theorem cross (hd : d^2 = t^2 + a^2*h) (he : e^2 = t^2 + b^2*h) :
    (a*e-b*d)*(a*e+b*d) = t^2 * (a-b) * (a+b) := by
  rw [mul_comm (_-_) (_+_),← sq_sub_sq,mul_pow,mul_pow,hd,he]
  ring

theorem quotient (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hd' : d^2 = t^2 + a^2*h) (he' : e^2 = t^2 + b^2*h) :
    |a/d-b/e| = t^2 * |a-b| * (a+b) / (d*e*(a*e+b*d)) := by
  have hp : 0 < a*e+b*d := by positivity
  have hh : a/d-b/e = t^2 * (a-b) * (a+b) / (d*e*(a*e+b*d)) := by
    rw [← cross hd' he']
    field_simp
  rw [hh,abs_div,abs_of_pos (mul_pos (mul_pos hd he) hp),abs_mul,abs_mul,
    abs_of_pos (add_pos ha hb),abs_of_nonneg (sq_nonneg _)]

theorem estimate (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hd : r ≤ d) (he : r ≤ e) (hd' : d^2 = t^2 + a^2*h)
    (he' : e^2 = t^2 + b^2*h) (hm : 0 ≤ M) (hy : y ≤ M*d) :
    |a/d-b/e| * y ≤ t^2 * M / r^2 * |a-b| := by
  have h₁ := hr.trans_le hd
  have h₂ := hr.trans_le he
  have hp : 0 < a*e+b*d := by positivity
  have hl : (a+b)*r ≤ a*e+b*d := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he ha.le) (mul_le_mul_of_nonneg_left hd hb.le)
  refine (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ?_
  rw [quotient ha hb h₁ h₂ hd' he',div_mul_eq_mul_div]
  calc
    _ ≤ (t^2 * |a-b| * (a+b) * (M*d)) / (d*r*((a+b)*r)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left he h₁.le) hl (by positivity) (by positivity))
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
