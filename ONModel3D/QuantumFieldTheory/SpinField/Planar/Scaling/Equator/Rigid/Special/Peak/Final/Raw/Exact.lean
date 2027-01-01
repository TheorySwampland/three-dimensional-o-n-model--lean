module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact reduction to dimensionless probe coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Equator.Quiet.Sphere

namespace Patch

variable {P : Tile} (e : Patch P B)
include e

theorem magnification (x : Point 2) :
    exp P.t*J P.s (P.source x) P.u = P.speed * (first P x/second P x) := by
  have h := D_pos e.curve.le P.center
  have hs := e.slot_positive P.center
  have ht := e.slot_positive (P.source x)
  unfold slotAt at hs ht
  rw [e.rate]
  unfold first second slotAt Source.Motion.J
  field_simp

theorem reduction (x : Point 2) :
    stretch P.s (P.source x) P.u = 1+2*third P x/(first P x*second P x) := by
  have h := D_pos e.curve.le P.center
  have h' := D_pos e.curve.le (P.source x)
  have hs := e.slot_positive P.center
  have ht := e.slot_positive (P.source x)
  unfold slotAt at hs ht
  unfold first second third slotAt stretch
  congr 1
  field_simp

theorem width_ratio (x : Point 2) :
    P.scale x = second P x ^ 2 / first P x := by
  have h := D_pos e.curve.le P.center
  have h' := D_pos e.curve.le (P.source x)
  have hs := e.slot_positive P.center
  have ht := e.slot_positive (P.source x)
  have hr := sqrt_pos.mpr e.curve
  have hh := e.sensor.1
  unfold slotAt at hs ht
  rw [Tile.scale,e.scale]
  simp only [first,second,slotAt,breadth,slot,chartScale,exp_shiftTime _ e.curve.le,
    quadratic_atPoint e.curve.le]
  field_simp

theorem tilt_ratio (x : Point 2) :
    P.tilt x = (second P x)⁻¹ • coeff P • P.source x := by
  have hs := e.slot_positive P.center
  have ht := e.slot_positive (P.source x)
  unfold slotAt at hs ht
  rw [Tile.tilt,skew,slot,quadratic_atPoint e.curve.le,atPoint,smul_smul,smul_smul]
  congr 1
  unfold second coeff slotAt
  field_simp

theorem exact_model (x : Point 2) : P.input x = model (datum P x) := by
  have hp := e.fast
  have h₁ : 0 < first P x := div_pos (D_pos e.curve.le _) (D_pos e.curve.le _)
  have h₂ : 0 < second P x := div_pos (e.slot_positive _) (e.slot_positive _)
  rw [Tile.input,e.width_ratio,e.tilt_ratio]
  simp only [model,datum]
  congr 1
  rw [Tile.density,jacobian,e.magnification,e.reduction]
  have ht : 0 < 1 + 2 * third P x / (first P x * second P x) := by
    rw [← e.reduction]
    exact one_pos.trans_le (stretch_range e.curve.le _ e.time).1
  field_simp

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
