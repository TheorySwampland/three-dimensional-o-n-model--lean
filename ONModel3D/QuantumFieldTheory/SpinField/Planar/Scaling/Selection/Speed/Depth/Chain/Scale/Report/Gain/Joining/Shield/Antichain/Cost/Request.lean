module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Required

/-! Stops that remain untouched cannot be inputs of the next central transition. This keeps them available for one joint probability test at the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

open Precision.Circuit.Roster (Core coreSites)
variable {H : ℝ} {D : Finset Site}
local notation "W₀" => (width m : ℝ)

open Acceleration.Register (Packet size)
open Turn.Draw (Marked)
variable {p : Marked} {Y I : Finset Site} {v : Finset (Finset Site)}
  {r u δ : ℝ}

include hr ha in
theorem required_live : required J A j ⊆ interest A j := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact stops_inside hy
  exact (descendant hr ha (Precision.Circuit.Roster.parent hy)).1

include hr ha in
theorem stops_separate (hI : I ⊆ required J A (j+1)) :
    Disjoint (sites A j) (coreSites J I) := by
  apply disjoint_left.mpr
  intro z hz hi
  exact (descendant hr ha (required_live hr ha (hI (Precision.Circuit.Roster.parent hi)))).2 hz

theorem core_card : (coreSites J I).card ≤ I.card * J.card := by
  refine card_biUnion_le.trans ?_
  have hh : (∑ _ ∈ I, J.card) = I.card * J.card := by simp
  exact (sum_le_sum (fun _ _ => card_image_le)).trans_eq hh

def changed (Y U : Finset Site) (v : Finset (Finset Site)) :=
  Y ∩ (U ∪ Acceleration.Register.support v)

def free (Y U : Finset Site) (v : Finset (Finset Site)) :=
  Y \ (U ∪ Acceleration.Register.support v)

theorem changed_card (hp : Packet H p.1) (hv : v ⊆ p.1) :
    (changed Y U v).card ≤ (U ∩ Y).card + size p.1 := by
  have hs : Acceleration.Register.support v ⊆ Acceleration.Register.support p.1 := by
    intro x hx
    obtain ⟨X,hX,hi⟩ := Acceleration.Register.mem_support.mp hx
    exact Acceleration.Register.subset_support (hv hX) hi
  rw [changed,inter_union_distrib_left,inter_comm Y U]
  exact (card_union_le ..).trans (Nat.add_le_add_left
    ((card_le_card (inter_subset_right.trans hs)).trans_eq hp.support_card) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
