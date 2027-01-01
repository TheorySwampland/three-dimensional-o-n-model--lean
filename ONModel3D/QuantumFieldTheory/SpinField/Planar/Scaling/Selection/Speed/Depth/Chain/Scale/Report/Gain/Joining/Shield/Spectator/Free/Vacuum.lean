module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Budget

/-! Taking the constant exterior cylinder on the very same mesh recovers the scalar budget used by calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

theorem Estimate.total (h : Estimate hν S p Q Δ k A B D H q) (hS : IsRawField S) (hp : p ≠ 0)
    (m : Mesh ν S p Q 1) (hx : Valid A B x) :
    Tendsto (fun j => ∫ σ, m.read hν (reading Q Δ k B x) j σ ∂ν.toMeasure) atTop
      (𝓝 (Table.diagram (normalizedKernel Q) Δ k B x)) :=
  Table.sample_limit hν hS hp m.vanishing m.law (h.clean x hx)
    (fun y _ => m.tracks y (Set.mem_univ _))

theorem Estimate.vacuum (h : Estimate hν S p Q Δ k A B D H q) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hx : Valid A B x) :
    |Table.diagram (normalizedKernel Q) Δ k B x| ≤ D ^ endpoints s * q ^ marks s := by
  obtain ⟨m⟩ := Mesh.exists hQ zero_le_one
  have hc : Cylinder ∅ (fun _ : Field 2 => (1:ℝ)) := ⟨∅,1,rfl⟩
  have ho : Clear B x ∅ := fun _ _ hy => hy.elim
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (h.total hS hp m hx).abs ?_
  filter_upwards [h.high x hx ho m hc (fun _ => abs_one.le) ε hε] with j hj
  simpa only [Zoom.response,Zoom.project,mul_one] using hj

theorem Estimate.budget {n : ℕ} (h : Estimate hν S p Q Δ k A B D H ((B⁻¹)^n))
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Flow.Grade.Budget (normalizedKernel Q) Δ k A B D n := by
  intro ω
  rw [pow_mul]
  exact h.vacuum hS hp hQ ω.2.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
