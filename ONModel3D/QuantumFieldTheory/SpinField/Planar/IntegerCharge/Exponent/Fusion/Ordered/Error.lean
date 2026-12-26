module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distinct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Costs
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Direct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Compare

/-! The two exterior costs are bounded separately. The remaining
ratio of propagators depends only on the two intermediate scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision Estimate
open Gram (physical f b)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {H p s t q C B : ℝ} {P Q T U : Pair}

theorem error (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shell H p P) (hT : Shell H s T)
    (hU : Shell H t U) (hQ : Shell H q Q) (hps : Gap H p s) (hst : Gap H s t)
    (htq : Gap H t q) :
    |b (physical ν z) P Q T U - f (physical ν z) P T * f (physical ν z) Q U| ≤
      8 * ratio Δ (spread H) * B^2 * (s/t)^(2*Δ) * fee Δ α p s * fee Δ α t q := by
  have hz := zone hP hT hU hQ hps (hst.le hP.base hT.pos) htq
  have hi := distinct hP hT hU hQ hps hst htq
  have hp := price h hb hz
  have hc := costs_raw hi (costs h hb hz (clear hT hU hst))
  have he := Gram.compare h hi hp hc
  have hl := hB.2.1 hP hT.pos
  have hr := hB.2.2 hQ hU.pos
  have hm := mul_le_mul hl hr hp.right.le (hp.left.le.trans hl)
  have hk := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hp.ratio.le) hp.middle.le
  rw [mul_assoc _ (left ..) (right ..)] at he
  refine ((le_div_iff₀' hp.near).mpr
    (he.trans (mul_le_mul_of_nonneg_left hm hk))).trans_eq ?_
  rw [← cap_div Δ hP.base hT.pos hU.pos]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
