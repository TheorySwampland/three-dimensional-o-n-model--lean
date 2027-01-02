module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Place

/-! The charged physical word is the disjoint union of original slot words in a common chart. Count its legs and marks exactly, including when the mark factor is smaller than one. -/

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

structure Parts (z : Space) (g : Graph) (h : ι → Graph) (S : Finset ι) : Prop where
  common : ∀ i, g.pole i = z
  assigned : ∀ i ∈ S, ∀ j, (h i).pole j = z
  unique : Function.Injective g.word.2
  simple : ∀ i ∈ S, Function.Injective (h i).word.2
  disjoint : (S : Set ι).Pairwise fun i j => Disjoint (nodes (h i).word) (nodes (h j).word)
  nodes_eq : nodes g.word = S.biUnion fun i => nodes (h i).word

theorem node_card (x : Family) (hx : Function.Injective x.2) :
    (nodes x).card = x.1 := by
  rw [nodes,card_image_of_injective _ hx,card_univ,Fintype.card_fin]

theorem node_sum (x : Family) (hx : Function.Injective x.2) :
    Flow.count x.2 = ∑ i ∈ nodes x, i.marks := by
  rw [nodes,sum_image hx.injOn]
  rfl

theorem Parts.length (p : Parts z g h S) :
    g.word.1 = ∑ i ∈ S, (h i).word.1 := by
  rw [← node_card g.word p.unique,p.nodes_eq,card_biUnion p.disjoint]
  exact sum_congr rfl fun i hi => node_card _ (p.simple i hi)

theorem Parts.marks (p : Parts z g h S) :
    Flow.count g.word.2 = ∑ i ∈ S, Flow.count (h i).word.2 := by
  rw [node_sum g.word p.unique,p.nodes_eq,sum_biUnion p.disjoint]
  exact sum_congr rfl fun i hi => (node_sum _ (p.simple i hi)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
