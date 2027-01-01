module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Dual

/-! A row and its radial representative agree on the two types of exterior tests simultaneously, without changing the chart or the field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open Selection.Letter.Packet.Field
open Plane.Vertex (Punctured offPole unit invertObservation inside outside)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Strong.Magnetic (info evaluate)
open Equator.Rigid (normalizedLaw)
open Stress.Multiple.Expansion.Window (kelvin_acts Block)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Shear.Net.Window (raw Atom)

variable (s : Radial.System Q Δ)

open NonGaussian (betaChi)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)

abbrev Index (Q : FieldLaw 2) (c : ℝ) := Bool × {a : Test Q c // Far a}

def waves (d : Scalar.Law Q c Δ) (i : Index Q c) :=
  (turn d i.1 i.2.property).wave

def modes (s : Radial.System Q Δ) (i : Index Q c) :=
  output s i.1 i.2.property

include hν hS hp hQ

theorem all_pair (d : Scalar.Law Q c Δ) (i j : Index Q c) :
    ⟪waves d i,waves d j⟫_ℂ = (⟪modes s i,modes s j⟫_ℝ : ℂ) :=
  gram s hν hS hp hQ d _ _ _ _

theorem represent (d : Scalar.Law Q c Δ) (y : E) :
    ∃ z : space Q, ∀ (e : Bool) (a : Test Q c) (ha : Far a),
      ⟪z,(turn d e ha).wave⟫_ℂ = (⟪y,output s e ha⟫_ℝ : ℂ) := by
  obtain ⟨z,hz⟩ := reverse (u := waves d) (v := modes s) (all_pair s hν hS hp hQ d) y
  exact ⟨z,fun e a ha => hz (e,⟨a,ha⟩)⟩

theorem extract (d : Scalar.Law Q c Δ) (z : space Q) :
    ∃ y : E, ∀ (e : Bool) (a : Test Q c) (ha : Far a),
      (⟪z,(turn d e ha).wave⟫_ℂ).re = ⟪y,output s e ha⟫_ℝ := by
  obtain ⟨y,hy⟩ := forward (u := waves d) (v := modes s) (all_pair s hν hS hp hQ d) z
  exact ⟨y,fun e a ha => hy (e,⟨a,ha⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
