module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Equator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine
import Mathlib.Tactic.Ring

/-! Reflecting a magnetic leg and then transporting it through the first exterior gives exactly the unreflected leg transported through the opposite exterior, including its tangent unit and color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Atlas (change north north_norm)
open Mixed (leg)
open Lens (pole)

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ}
    {x y : Leg} (v : Lens.View F c r)

def side (v : Lens.View F c r) (x : Leg) :=
  placeLeg v.pose (leg north v.axis x)

theorem center (x : Leg) : (side v x).1 = v.normalize x.1 :=
  add_comm _ _

theorem unit (x : Leg) :
    (side v x).2.1.val = v.scale.val * (Mixed.scale north v.axis x.1).val * x.2.1.val :=
  (mul_assoc ..).symm

structure Reflected (c : Point 2) (r : ℝ) (x y : Leg) : Prop where
  center : y.1 = reflected c r x.1
  unit : y.2.1.val = dilation c r x.1 * x.2.1.val
  color : y.2.2 = x.2.2

theorem side_reflected (hx : x.1 ≠ c) (ha : x.1 ≠ v.pole) (hb : y.1 ≠ v.pole)
    (he : Reflected c r x y) :
    side v y = leg (-north) north (side v x) := by
  rw [he.center] at hb
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) he.color)
  · change (side v y).1 = change (-north) north (side v x).1
    rw [center,center,he.center,normalize_reflected v hx ha hb]
  change (side v y).2.1.val =
    (Mixed.scale (-north) north (side v x).1).val * (side v x).2.1.val
  rw [unit,unit,center,he.center,he.unit,← mul_assoc,transport v hx ha hb,mul_assoc]

theorem common (z : Atlas.Space) (hx : x.1 ≠ c) (ha : x.1 ≠ v.pole) (hb : y.1 ≠ v.pole)
    (he : Reflected c r x y) :
    leg (pole true) z (side v y) = leg (pole false) z (side v x) := by
  rw [side_reflected v hx ha hb he]
  have hd : (side v x).1 ∈ Atlas.openDomain (-north) north := by
    rw [center]
    exact domain (normalize_ne v hx ha (he.center ▸ hb))
  change leg north z (leg (-north) north (side v x)) = leg (-north) z (side v x)
  simp only [leg,Mixed.compose south north_norm hd z,Mixed.scale_two south north_norm hd z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
