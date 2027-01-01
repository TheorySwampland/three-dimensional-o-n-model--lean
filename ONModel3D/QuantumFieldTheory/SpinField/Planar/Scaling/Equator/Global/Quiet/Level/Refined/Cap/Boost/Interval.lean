module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Exchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The disk modular group written as a translation, a positive
dilation and the opposite translation. Its coordinate is the hyperbolic
tangent of half the modular parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Thermal.Dose.Transport.Physical (Triangle)
open UniqueCFT.Geometry.Wedge (Flow)
open Real (exp log)

variable {D : Type*} [Group D] {l u k m s : Flow D} (h : Triangle l u k m s)

include h

theorem interval {b : ℝ} (hb : |b| < 1) :
    u (-1) * l (log 2) * m (log ((1+b)/(1-b))) * (u (-1) * l (log 2))⁻¹ =
      u b * l (log (1-b^2)) * k b := by
  let t := log ((1+b)/(1-b))
  let w := exp (-(log 2))*(1-exp (-t))
  let a := 1+exp t*w
  have hm := sub_pos.mpr (abs_lt.mp hb).2
  have hp : 0 < 1+b := by linarith only [(abs_lt.mp hb).1]
  have hs : 0 < 1-b^2 := by
    rw [← one_pow 2,sq_sub_sq]
    exact mul_pos hp hm
  have ht : exp t = (1+b)/(1-b) := Real.exp_log (div_pos hp hm)
  have hw : w = b/(1+b) := by
    dsimp only [w]
    rw [Real.exp_neg,Real.exp_log two_pos,Real.exp_neg,ht,inv_div]
    field_simp
    ring
  have ha : a = (1-b)⁻¹ := by
    dsimp only [a]
    rw [ht,hw]
    field_simp
    ring
  have hz : 0 < a := ha.symm ▸ inv_pos.mpr hm
  have h₁ : -1 + exp t/a = b := by
    rw [ha,ht]
    field_simp
    ring
  have h₂ : exp t*(w/a) = b := by
    rw [ha,ht,hw]
    field_simp
  have h₃ : -(2*log a)+t = log (1-b^2) := by
    apply Real.exp_injective
    rw [Real.exp_add,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hz,ht,ha,Real.exp_log hs]
    field_simp
    ring
  rw [interval_word h,exchange_back h (v := exp t) (w := w) hz]
  calc
    _ = (u (-1) * u (exp t / a)) * (l (-(2*log a)) * (k (w/a) * l t)) := by
      simp only [mul_assoc]
      rfl
    _ = _ := by
      rw [← u.add,h₁,slide h,h₂,← mul_assoc (l _),← l.add,h₃,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
