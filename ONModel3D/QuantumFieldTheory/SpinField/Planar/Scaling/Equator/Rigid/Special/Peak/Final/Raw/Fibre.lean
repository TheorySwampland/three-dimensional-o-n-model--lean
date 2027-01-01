module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tile
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration of the centered sensor does not cost any inverse power
of its width. The remaining factor is the volume of a parameter cube
in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

theorem factor_pos : 0 < P.factor := pow_pos (mul_pos e.positive e.fast) _

theorem select (z w : Point 2) :
    (∫ x, P.side^3*P.density x * (P.width⁻¹^3 *
      P.body z w (P.width⁻¹ • (w-P.sample x)))) = P.test z w := by
  let f (p : Point 2) := P.width⁻¹^3 * P.body z w (P.width⁻¹ • (w-p))
  let g (x : Point 2) := jacobian P.t P.s x P.u * f (moving P.t P.s x P.u)
  change (∫ x, P.side^3 * jacobian P.t P.s (P.source x) P.u *
    f (moving P.t P.s (P.source x) P.u)) = _
  simp only [mul_assoc]
  change (∫ x, P.side^3 * g (P.center + P.side • x)) = _
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg (hR := e.positive.le)
    _ (fun y => g (P.center + y)) P.side,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_eq_mul,
    mul_inv_cancel_left₀ (pow_pos e.positive 3).ne',integral_add_left_eq_self]
  unfold g
  rw [integral_moving P.t e.curve.le e.time]
  unfold f
  rw [integral_const_mul,integral_sub_left_eq_self
    (fun p => P.body z w (P.width⁻¹ • p)) volume w,
    Measure.integral_comp_inv_smul_of_nonneg _ (P.body z w) e.narrow.le,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_eq_mul,
    inv_pow,inv_mul_cancel_left₀ (pow_pos e.narrow 3).ne']
  rfl

theorem test_eq (z w : Point 2) :
    (∫ x, Axis.ramp x z * P.kernel x w) = P.factor⁻¹ * P.test z w := by
  rw [← e.select z w,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hd : 0 < P.density x := jacobian_pos _ e.curve.le _ e.time
  dsimp only [Tile.body]
  rw [smul_inv_smul₀ e.narrow.ne',sub_sub_cancel,e.index_sample,
    input,form,weight,kernel,smul_comm (P.scale x),factor]
  have hs := e.positive
  have hj := e.fast
  field_simp

theorem kernel_eq (hx : P.h ≤ ‖atPoint P.s (P.source x)‖) (w : Point 2) :
    P.kernel x w = cut (1/4) x *
      (probeFactor P.t P.s (P.source x) P.u *
        Source.Lattice.direction P.t P.s P.h (P.source x) P.u w) := by
  have hw := e.narrow
  have he : P.width⁻¹ * P.scale x = (P.h * breadth P.t P.s (P.source x) P.u)⁻¹ := by
    rw [scale,div_eq_mul_inv,inv_mul_cancel_left₀ hw.ne']
  rw [kernel,← mul_pow,smul_smul,he,centered_sensor P.t e.curve e.time e.sensor hx]
  rfl

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
