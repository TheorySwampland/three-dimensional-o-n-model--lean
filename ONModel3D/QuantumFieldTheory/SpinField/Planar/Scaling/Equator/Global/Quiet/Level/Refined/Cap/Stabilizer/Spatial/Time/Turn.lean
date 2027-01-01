module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Diagonal
import Mathlib.Tactic.FinCases

/-! The unit disk polar conjugation becomes the reflection of the second spatial coordinate on the half-space chart. Undoing the quarter turn converts it into time reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace Real

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

local notation "τ" => ConstructiveQFT.Model.Ising3D.ScalingLimit.FieldMirror.reflect (coordinateFieldMirror 0)
local notation "F" => ConstructiveQFT.Model.Ising3D.ScalingLimit.FieldMirror.reflectTest (coordinateFieldMirror 0)
local notation "B₀" => Stress.reflection (QFTInfra.CFT.axis 0)

open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Disk (centreTest centreTest_circle kelvin_pairs)
open Cayley (pole positive joint joint_center)

def back (d : Scalar.Law Q c Δ) (a : Test Q c) :=
  transform d (radial d (transform d a))

theorem back_value (d : Scalar.Law Q c Δ) (a : Test Q c) (x : Point 2) :
    (back d a).f x = a.f (Cayley.flip x) := by
  rw [back,← Cayley.flip_value,Cayley.involution]

theorem back_wave (d : Scalar.Law Q c Δ) (a : Test Q c) :
    Disk.toDisk d.scales d.conformal d.plane one_pos (back d a).wave =
      (radial d (transform d a)).wave := (back d a).circle_wave d pole positive |>.trans
    (congrArg Scalar.Test.wave (Cayley.involution d _))

theorem exchange (x : Point 2) :
    tiltMatrix (π/2) *ᵥ Cayley.flip x = τ (tiltMatrix (π/2) *ᵥ x) := by
  ext i
  fin_cases i
  · change (tiltMatrix (π/2) *ᵥ Cayley.flip x) 0 = τ _ 0
    simp [tiltMatrix_zero,Cayley.flip_zero,Cayley.flip_two,coordinateFieldMirror_reflect_apply]
  · change (tiltMatrix (π/2) *ᵥ Cayley.flip x) 1 = τ _ 1
    simp [tiltMatrix_one,Cayley.flip_one,coordinateFieldMirror_reflect_apply]
  change (tiltMatrix (π/2) *ᵥ Cayley.flip x) 2 = τ _ 2
  simp [tiltMatrix_two,Cayley.flip_zero,Cayley.flip_two,coordinateFieldMirror_reflect_apply]

theorem mixed (d : Scalar.Law Q c Δ) (ha : Far a) (x : Point 2) :
    (back d (Pose.turn d ha)).f (point 0 x) =
      F (transform d (radial d a)).f (tiltMatrix (π/2) *ᵥ x) := by
  have he (y : Point 2) : τ (Cayley.flip y) = Cayley.flip (τ y) := by
    ext i
    fin_cases i <;> simp [coordinateFieldMirror_reflect_apply,Cayley.flip]
  rw [back_value,← Port.first,Channel.turn_apply,exchange,Cayley.exchange,he,value]
  exact Cayley.flip_value d _ _

theorem reverse (d : Scalar.Law Q c Δ) (ha : Far a) (w : Field 2) :
    Level.value c (back d (Pose.turn d ha)).f (zeroMirror w) =
      Level.value c (F (transform d (radial d a)).f) (tiltField (-(π/2)) w) := by
  change c*zeroMirror w (componentTest 0 (back d (Pose.turn d ha)).f) =
    c*tiltField (-(π/2)) w (componentTest 0 (F (transform d (radial d a)).f))
  refine congrArg (c * ·) ?_
  refine (zeroMirror_component w 0 (back d (Pose.turn d ha)).f).trans ?_
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply]
  change (back d (Pose.turn d ha)).f (point 0 x) • EuclideanSpace.single (0 : Fin 2) (1:ℝ) =
    F (transform d (radial d a)).f (tiltMatrix (- -(π/2)) *ᵥ x) •
      EuclideanSpace.single (0 : Fin 2) (1:ℝ)
  rw [neg_neg,mixed]

theorem joint_back (d : Scalar.Law Q c Δ) (ha : Far a) (hb : Far b) :
    Cayley.pairing Q c Channel.product (back d (Pose.turn d ha)).f (Pose.turn d hb).f =
      Cayley.joint Q c Channel.product (F (radial d a).f) b.f := by
  rw [← joint_transform d (radial d a) b]
  let f := F (transform d (radial d a)).f
  let g := (transform d b).f
  refine Eq.trans ?_ ((d.tilts (-(π/2))).integral_comp (tiltField (-(π/2))).measurableEmbedding
    (fun w => Channel.product (Level.value c f w) (Level.value c g w)))
  rw [← Port.first d hb]
  exact integral_congr_ae (.of_forall fun w =>
    congrArg₂ Channel.product (reverse d ha w) (Channel.plain d false hb w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
