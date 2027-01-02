module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Core

/-! A later live parent forces each daughter to be live and not yet stopped. In particular an earlier stop never has an ancestor in a later requested subtree. -/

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

def interest (A : Finset L.Index) (j : ℕ) :=
  (layer A j).image (fun z => z.val.2)

theorem mem_interest :
    x ∈ interest A j ↔ ∃ h : (j,x) ∈ L.nodes, (⟨(j,x),h⟩ : ↥L.nodes) ∈ live A := by
  constructor
  · intro hx
    obtain ⟨⟨⟨k,z⟩,hz⟩,hk,he⟩ := mem_image.mp hx
    change z = x at he
    have hh : k = j := (mem_filter.mp hk).2
    subst k
    subst z
    exact ⟨hz,(mem_filter.mp hk).1⟩
  rintro ⟨h,hi⟩
  exact mem_image.mpr ⟨⟨(j,x),h⟩,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩

theorem stops_inside : sites A j ⊆ interest A j := by
  intro z hz
  obtain ⟨i,hi,hj⟩ := (sites_iff _).mp hz
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨first_live hi,congrArg Prod.fst hj⟩,
    congrArg Prod.snd hj⟩

include hr ha in
theorem descendant (h : index 0 m x ∈ interest A (j+1)) :
    x ∈ interest A j ∧ x ∉ sites A j := by
  obtain ⟨hy,hv⟩ := mem_interest.mp h
  let y := index 0 m x
  let d := offset m x
  have he : L.down j y d = x := by
    rw [hr (j+1) y j rfl]
    exact add_sub_cancel _ _
  let a : ↥L.nodes := ⟨(j,L.down j y d),L.closed j y hy d⟩
  have hv' : a ∈ live A := child_live (d := d) hv rfl
  have hp : Sum.inr a ∉ A := child_off ha hv d
  rw [← he]
  refine ⟨mem_interest.mpr ⟨a.property,hv'⟩,fun h => ?_⟩
  obtain ⟨b,hb,he⟩ := (sites_iff _).mp h
  exact hp ((show b = a from Subtype.ext he) ▸ hb)

include hr ha in
theorem outside (hi : i < j) (hx : x ∈ sites A i) :
    ancestor m (j-i) x ∉ interest A j := by
  induction j, hi using Nat.le_induction with
  | base =>
    rw [show i+1-i = 1 by omega]
    exact fun h => (descendant hr ha h).2 hx
  | succ j hj ih =>
    rw [show j+1-i = (j-i)+1 by omega,Experiment.Reading.ancestor_add]
    exact fun h => ih (descendant hr ha h).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
