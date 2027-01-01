module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Insertion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension

/-! A single scale-covariant conformal cluster supplies a magnetic stress
primary, its Ward normalization and the common spherical record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical Critical.Interaction MeasureTheory NonGaussian
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Plane
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo exists_stress_of_scales)
open Planar.Stress (magneticExtension)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Insertion.Radial (Primary)

structure Tensor (Q : FieldLaw 2) (Δ : ℝ) where
  system : System Q Δ
  joint : Vertex.Joint Q
  tensor : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)
  stress : Traction.Stress system tensor
  spin : SpinTwo (magneticExtension (normalizedKernel Q)) Δ (fun i j => (tensor i j).val)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem Tensor.of_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Equator.Magnetic.kernel Q) Δ) : Nonempty (Tensor Q Δ) := by
  have s := Rigid.Special.Radial.primary_system hν hS hp (Q := Q) ⟨hQ,Δ,hs,hc⟩
  rw [Equator.Law.dimension_eq hν hS hp hQ hs] at s
  obtain ⟨T,hT,hspin⟩ := exists_stress_of_scales hν hS hp hQ hs s
  exact ⟨s,Vertex.joint s hν hS hp hQ,T,hT,hspin⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
