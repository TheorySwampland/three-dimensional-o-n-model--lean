module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Orthogonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Tilting an exterior Euclidean generator implements the real rotation in the time and second spatial directions, with the sign fixed by the test pullback. -/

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

open scoped Matrix
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem tilted (θ : ℝ) : tiltMatrix θ = planeFrame 0 2 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltMatrix,planeFrame]

theorem rotated (d : Scalar.Law Q c Δ) (ha : Far a) (hg : a.Good θ) :
    Far (a.turn d.tilts hg) := by
  intro x hx
  have he := ha _ (a.rotated_support (θ := θ) hx)
  rwa [height (tiltMatrix_orthogonal (-θ))] at he

theorem angle (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ)
    (ha : Far a) (hg : a.Good θ) :
    output s false (rotated d ha hg) =
      Stress.Insertion.Radial.turn G₀ Δ 0 2 θ (output s false ha) := by
  rw [Stress.Insertion.Radial.turn,← tilted]
  refine orthogonal s hν hS hp hQ d (tiltMatrix_orthogonal θ) ha _ fun x => ?_
  rw [tiltMatrix_transpose]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
