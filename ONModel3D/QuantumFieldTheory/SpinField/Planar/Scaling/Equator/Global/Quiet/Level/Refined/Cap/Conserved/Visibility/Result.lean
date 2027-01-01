module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular

/-! Exterior positive readings and all single-colour point words generate the same closed real subspace. In particular this space is stable under the full spatial orthogonal group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open NonGaussian (betaChi)
open Stress.Insertion.Radial (spatial spatial_state)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem core (h : Joint Q) (d : Scalar.Law Q c Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Mode.core s c = monochrome Q Δ := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (closed Q Δ)
    rintro _ ⟨⟨a,ha⟩,rfl⟩
    exact output s h d ha
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (Mode.closed s c)
  rintro _ ⟨n,y,hy,rfl⟩
  exact extend s (Rigid.normalized_analytic hν hS hp hQ) _ _ (Mode.closed s c)
    (fun _ hx hu => upper_word s h d (scale_ne d hν hS hp hQ) hx hu) hy

include s in
theorem spatial_mem {B : Stress.Tensor} (hB : B.transpose * B = 1)
    {z : E} (hz : z ∈ monochrome Q Δ) : spatial G₀ Δ B z ∈ monochrome Q Δ := by
  let U := (monochrome Q Δ).comap (spatial G₀ Δ B).toLinearMap
  have hu : IsClosed (U : Set E) := (closed Q Δ).preimage (spatial G₀ Δ B).continuous
  suffices h : monochrome Q Δ ≤ U from h hz
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hu
  rintro _ ⟨n,x,hx,rfl⟩
  change spatial G₀ Δ B (state G₀ Δ (fun _ => 0) x) ∈ monochrome Q Δ
  rw [spatial_state s.geometry.conformal hB _ hx]
  exact point _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
