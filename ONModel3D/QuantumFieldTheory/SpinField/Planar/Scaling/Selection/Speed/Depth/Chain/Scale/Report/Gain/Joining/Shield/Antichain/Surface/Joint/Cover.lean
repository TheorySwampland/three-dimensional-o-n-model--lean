module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Parts

/-! The charged joint reading and its individual native slots have identical point locations and opening radii in the common projection. Additional auxiliary markers may already be present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Spherical.Mixed (Graph)
open Seed.Cap.Occupied.History (Cloud)
open scoped Classical
variable {ι : Type} {S : Finset ι} {g : Graph} {h : ι → Graph} {z : Space}
    {a b : Cloud} {D L : ℝ}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History.Cloud (actual)

theorem Parts.project (p : Parts z g h S) (i : Fin g.word.1) :
    ∃ k ∈ S, ∃ j, (h k).point j = g.point i ∧ (h k).initialScale j = g.initialScale i := by
  have hi : g.word.2 i ∈ nodes g.word := mem_nodes.mpr ⟨i,rfl⟩
  rw [p.nodes_eq] at hi
  obtain ⟨k,hk,hjk⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj⟩ := mem_nodes.mp hjk
  refine ⟨k,hk,j,?_,?_⟩
  · rw [Graph.point,Graph.point,p.assigned k hk,p.common,hj]
  rw [Graph.initialScale,Graph.initialScale,hj]

theorem Parts.cover (p : Parts z g h S) (D : ℝ)
    (ha : ∀ i, b.Contains (a.point i) (a.height i))
    (hh : ∀ k ∈ S, ∀ i, b.Contains ((h k).point i) ((h k).initialScale i)) :
    (a.add (actual g)).cost D ≤ b.cost D := by
  refine Cloud.dominate _ _ ?_ _
  rintro (i|i)
  · exact ha i
  obtain ⟨k,hk,j,h₁,h₂⟩ := p.project i
  have he := hh k hk j
  rw [h₁,h₂] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
