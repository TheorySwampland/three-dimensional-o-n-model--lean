module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular

/-! After a fixed radial contraction the infinitesimal rotation is a bounded real linear map on the entire magnetic Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

open Stress.Insertion.Radial (spatial planeFrame)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {B : Stress.Tensor} {b : Test Q c} {θ : ℝ}

open Stress.Insertion.Radial (Regular raised lowered interior_tangent transverse_bound)
open ContinuousLinearMap (adjoint)

theorem velocity (s : Radial.System Q Δ) (ht : Regular t) :
    ∃ V : E →L[ℝ] E, ∀ x : E,
      HasDerivAt (fun θ => Stress.Insertion.Radial.turn G₀ Δ 0 2 θ (fₜ (t*t) x)) (V x) 0 := by
  let A := raised G₀ Δ ht.radius
  let C := lowered G₀ Δ ht.radius
  let V := (1/2:ℝ) • ((adjoint (A 2)).comp (A 0) - (adjoint (C 0)).comp (C 2))
  have hn : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨V,fun x => ?_⟩
  exact (interior_tangent s.geometry.conformal s.geometry.bounded
    (transverse_bound s.geometry.conformal s.geometry.bounded) ht hn x).derivative
      s.geometry.conformal hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
