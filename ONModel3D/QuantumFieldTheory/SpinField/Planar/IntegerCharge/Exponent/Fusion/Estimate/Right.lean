module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! The remote pair is separated from both labels of the mixed pair.
The labels themselves may coincide. Their diameter enters through
the nonnegative power in the two-width estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Gram (f)
open Quad (d d_nonneg)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q T U : Pair} {H C s t R : ℝ}

theorem right_mixed (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) {u v : Point 2} (hc : Clear R Q (u,v))
    (hw : d u v ≤ 2*H*t) :
    f (padded ν z) Q (u,v) < right Δ α C H t R Q := by
  have hR := hz.remote
  have hC := zero_lt_one.trans_le hb.one
  have hQ := hz.far_pos
  have hd := Real.rpow_le_rpow (div_nonneg (d_nonneg u v) hR.le)
    (div_le_div_of_nonneg_right hw hR.le) h.pos.le
  refine lt_of_le_of_lt (hb.double hR hc) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ C * (green Δ R)^2 * (width Q / R)^α)) ?_
  refine lt_of_eq_of_lt ?_ (div_lt_self (right_pos h hb hz) (by norm_num : (1:ℝ) < 4))
  unfold right
  ring

theorem right_in (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) {u v : Point 2}
    (hu : u ∈ ends T ++ ends U) (hv : v ∈ ends T ++ ends U) :
    f (padded ν z) Q (u,v) < right Δ α C H t R Q :=
  right_mixed h hb hz (hz.clear hu hv) (hz.width_le hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
