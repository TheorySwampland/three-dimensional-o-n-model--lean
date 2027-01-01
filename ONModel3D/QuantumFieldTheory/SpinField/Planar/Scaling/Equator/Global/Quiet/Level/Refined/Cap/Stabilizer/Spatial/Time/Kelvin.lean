module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Entry
import Mathlib.Tactic.FinCases

/-! Reflecting just one time variable commutes with the Kelvin operation and with the spatial Cayley chart. -/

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

theorem kelvin_mirror (Δ : ℝ) {f : RealTest} (hf : UniqueCFT.Kelvin.Good f) :
    kelvin Δ (F f) = F (kelvin Δ f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [kelvin_acts Δ _ (good hf),value,value,kelvin_acts Δ _ hf]
  have hi : UniqueCFT.Kelvin.inv (τ x) = τ (UniqueCFT.Kelvin.inv x) := by
    change (radius (τ x)^2)⁻¹ • τ x = τ ((radius x^2)⁻¹ • x)
    rw [map_smul,Channel.radius_mirror]
  change radius x ^ (2*Δ-6) * f (τ (UniqueCFT.Kelvin.inv x)) =
    radius (τ x) ^ (2*Δ-6) * f (UniqueCFT.Kelvin.inv (τ x))
  rw [hi,Channel.radius_mirror]

theorem transport (d : Scalar.Law Q c Δ) (a : Test Q c) :
    centreTest Δ pole positive (F (transform d a).f) =
      kelvin Δ (centreTest Δ pole positive (F a.f)) := by
  rw [scale,scale,kelvin_mirror _ (Disk.centreTest_good Δ pole positive a.inside)]
  exact congrArg (coordinateFieldMirror 0).reflectTest (centreTest_circle Δ pole positive a.f)

theorem joint_transform (d : Scalar.Law Q c Δ) (a b : Test Q c) :
    Cayley.joint Q c Channel.product (F (transform d a).f) (transform d b).f =
      Cayley.joint Q c Channel.product (F a.f) b.f := by
  rw [← joint_center d Channel.product pole positive,← joint_center d Channel.product pole positive (F a.f)
    b.f,transport]
  change Cayley.joint Q c Channel.product _ (centreTest Δ pole positive (Disk.circleTest Δ pole positive b.f)) = _
  rw [centreTest_circle]
  have he := kelvin_pairs d.conformal d.plane (fun _ : Fin 2 => 0)
    ![centreTest Δ pole positive (F a.f),centreTest Δ pole positive b.f]
    (by
      intro i
      fin_cases i
      · change UniqueCFT.Kelvin.Good (centreTest Δ pole positive (F a.f))
        rw [scale]
        exact good (Disk.centreTest_good Δ pole positive a.inside)
      exact Disk.centreTest_good Δ pole positive b.inside)
    (fun t => Channel.product (c*t 0) (c*t 1))
    (Channel.measurable.comp (show Measurable (fun t : Fin 2 → ℝ => (c*t 0,c*t 1)) by fun_prop))
  exact he.integral.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
