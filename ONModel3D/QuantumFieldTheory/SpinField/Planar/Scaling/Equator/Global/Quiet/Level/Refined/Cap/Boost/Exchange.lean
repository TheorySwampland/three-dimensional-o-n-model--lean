module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Exchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A positive denominator allows the opposite translation to be
moved to the right in the actual group. This keeps track of the lift
without comparing projective matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Thermal.Dose.Transport.Physical (Triangle)
open UniqueCFT.Geometry.Wedge (Flow)
open Real (exp log)

variable {D : Type*} [Group D] {l u k m s : Flow D} (h : Triangle l u k m s)

include h

theorem exchange_back {v w : ℝ} (hz : 0 < 1+v*w) :
    k w * u v =
      u (v/(1+v*w)) * l (-(2 * log (1+v*w))) * k (w/(1+v*w)) := by
  have hz' : 0 < 1+(-v)*(-w) := by rwa [neg_mul_neg]
  have he : exp (-(2*log (1+v*w))) * ((1+v*w)*v) = v/(1+v*w) := by
    rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hz]
    field_simp
  calc
    _ = (u (-v) * k (-w))⁻¹ := by rw [mul_inv_rev,← k.neg,← u.neg,neg_neg,neg_neg]
    _ = _ := by
      rw [h.exchange hz',neg_mul_neg,mul_inv_rev,mul_inv_rev,← l.neg,← u.neg,← k.neg,
        mul_neg,neg_neg,neg_div,neg_neg,← mul_assoc,h.up,he]

theorem slide (t w : ℝ) : k w * l t = l t * k (exp t*w) := by
  rw [h.down,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem interval_word (t : ℝ) :
    u (-1) * l (log 2) * m t * (u (-1) * l (log 2))⁻¹ =
      u (-1) * (k (exp (-(log 2))*(1-exp (-t))) * u (exp t)) * l t := by
  have hm : l (log 2) * m t * (l (log 2))⁻¹ =
      k (exp (-(log 2))*(1-exp (-t))) * l t := by
    rw [h.left,← mul_assoc,h.down,mul_assoc (k _), (l.commute (log 2) t).eq,
      mul_assoc,mul_assoc,mul_inv_cancel,mul_one]
  calc
    _ = u (-1) * (l (log 2) * m t * (l (log 2))⁻¹) * u 1 := by
      rw [mul_inv_rev,← u.neg,neg_neg]
      simp only [mul_assoc]
    _ = _ := by
      rw [hm]
      simp only [mul_assoc,h.up,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
