module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Magnetic

/-! Keep exactly the subtrees whose stop values have not been
prescribed. Their raw sites are disjoint from every activated
subtree and lie inside the excluded price cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (Descends daughter below below_closed below_self mem_below
  earlier root shadows indexDecidable stopDecidable)
open Frontier.Letter.Physical.Window (touching touch_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open Recovery.Layer.Band.Tree (child offset)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m n i k ℓ N l : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {A S : Finset L.Index} {x : L.Index} {z : Site}

open Frontier.Letter.Physical (Closed)
open Frontier.Letter.Physical.Window (touch_iff)
variable {J₀ : Finset ↥A} {i : ↥A}

def unseen (A : Finset L.Index) (J₀ : Finset ↥A) :=
  J₀ᶜ.biUnion fun i => Frontier.Letter.Physical.below L i.val

theorem in_unseen (hi : i ∉ J₀) : i.val ∈ unseen A J₀ :=
  mem_biUnion.mpr ⟨i,mem_compl.mpr hi,below_self ..⟩

theorem unseen_closed (A : Finset L.Index) (J₀ : Finset ↥A) : Closed (unseen A J₀) := by
  intro z hz d
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨i,hi,below_closed L i.val z he d⟩

def raw (A : Finset L.Index) (J₀ : Finset ↥A) := pixels L (unseen A J₀)

theorem raw_iff {z : Site} :
    z ∈ raw A J₀ ↔ ∃ i : ↥A, i ∉ J₀ ∧ z ∈ pixels L (Frontier.Letter.Physical.below L i.val) := by
  rw [raw,pixel_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
    exact ⟨i,mem_compl.mp hi,pixel_iff.mpr ⟨p,hh,rfl⟩⟩
  rintro ⟨i,hi,hz⟩
  obtain ⟨p,hp,rfl⟩ := pixel_iff.mp hz
  exact ⟨p,mem_biUnion.mpr ⟨i,mem_compl.mpr hi,hp⟩,rfl⟩

theorem raw_disjoint (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
    (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j)) (hi : i ∈ J₀) :
    Disjoint (raw A J₀) (pixels L (Frontier.Letter.Physical.below L i.val)) := by
  refine disjoint_left.mpr ?_
  intro z hz hy
  obtain ⟨j,hj,hh⟩ := raw_iff.mp hz
  obtain ⟨p,hp,he⟩ := pixel_iff.mp hh
  obtain ⟨q,hq,hf⟩ := pixel_iff.mp hy
  have hn : j.val ≠ i.val := fun h => hj ((Subtype.ext h : j = i).symm ▸ hi)
  have ht := L.slot_unique (j := .inl p) (k := .inl q) rfl (he.trans hf.symm)
  exact disjoint_left.mp (hd j.property i.property hn) hp (ht.symm ▸ hq)

theorem raw_sites (L : Experiment.Layout m) (hl : L.Separate)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
    {A : Finset (L.grow (k+1)).Index} (ha : A ⊆ earlier (L.grow (k+1)) k)
    (hn : ∀ x ∈ A, ∃ z, x = Sum.inr z) (J₀ : Finset ↥A) :
    raw A J₀ ⊆ sites (L.grow (k+1)) hz (touching hz A) := by
  intro z h
  obtain ⟨i,_,hh⟩ := raw_iff.mp h
  obtain ⟨v,⟨hv,hx⟩,_⟩ := owns L hl hz ha hn i.property
  obtain ⟨p,hp,rfl⟩ := pixel_iff.mp hh
  exact mem_biUnion.mpr ⟨v,hv,pixel_iff.mpr
    ⟨p,(mem_below.mp hp) _ ((shadows hz).closed v) hx,rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
