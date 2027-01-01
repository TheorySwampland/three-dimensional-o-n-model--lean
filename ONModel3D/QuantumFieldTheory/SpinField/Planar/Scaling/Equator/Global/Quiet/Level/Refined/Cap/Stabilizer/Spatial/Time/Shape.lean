module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The reflected source is compact, avoids the pole and is the pullback by the orthogonal time reflection. -/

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

open Stress.WardFlux.Chart (axis_ne axis_reflection)
open Stress.Geometry (reflection_orthogonal reflection_symm)

theorem orthogonal : (B₀)ᵀ * B₀ = 1 := reflection_orthogonal (axis_ne 0)

theorem reflected (x : Point 2) : (B₀)ᵀ *ᵥ x = τ x := by
  rw [reflection_symm,axis_reflection]
  ext i
  fin_cases i <;> simp [QFTInfra.CFT.axis,coordinateFieldMirror_reflect_apply]
  ring

theorem value (f : RealTest) (x : Point 2) : F f x = f (τ x) := rfl

theorem compact {f : RealTest} (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(F f) :=
  hf.comp_homeomorph (coordinateFieldMirror 0).reflect.toHomeomorph

theorem support {f : RealTest} (hx : x ∈ tsupport ⇑(F f)) : τ x ∈ tsupport ⇑f :=
  tsupport_comp_subset_preimage _ (coordinateFieldMirror 0).reflect.continuous hx

theorem good {f : RealTest} (hf : UniqueCFT.Kelvin.Good f) :
    UniqueCFT.Kelvin.Good (F f) := by
  refine ⟨compact hf.1,fun hz => ?_⟩
  have h := support hz
  rw [map_zero] at h
  exact hf.2 h

theorem scale (f : RealTest) (Δ : ℝ) (w : ℂ) (hR : 0 < R) :
    Disk.centreTest Δ w hR (F f) = F (Disk.centreTest Δ w hR f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [Disk.centreTest_apply,value,value,Disk.centreTest_apply,
    map_add (coordinateFieldMirror 0).reflect,map_smul (coordinateFieldMirror 0).reflect,Channel.plane]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
