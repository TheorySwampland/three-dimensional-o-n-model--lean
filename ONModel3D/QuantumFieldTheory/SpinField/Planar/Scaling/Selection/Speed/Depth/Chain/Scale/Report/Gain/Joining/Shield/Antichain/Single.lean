module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Freeze

/-! A test on finitely many sites of one generation is a genuine stopping antichain. Its budget is the number of tested sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable {i j N : ℕ} {S V : Finset Site} (h : ∀ z ∈ S, (i,z) ∈ L.nodes)

def stamp (z : ↥S) : L.Index := Sum.inr ⟨(i,z.val),h _ z.property⟩

def single := univ.image (stamp h)

theorem stamp_mem (z : ↥S) : stamp h z ∈ single h := mem_image_of_mem _ (mem_univ _)

theorem single_card : (single h).card ≤ S.card := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_coe]

theorem single_node (x : L.Index) (hx : x ∈ single h) :
    ∃ z, x = Sum.inr z := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,rfl⟩

theorem single_level {x : L.Index} (hx : x ∈ single h) : L.level x = i+1 := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  rfl

theorem single_apart (hl : L.Separate) : (single h : Set L.Index).Pairwise fun x y =>
    Disjoint (below L x) (below L y) :=
  fun _ hx _ hy he => below_apart hl ((single_level h hx).trans (single_level h hy).symm) he

theorem single_other (hj : j ≠ i) : Stop.sites (single h) j = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨v,hv,he⟩ := (Stop.sites_iff _).mp hy
  have hk : v.val.1+1 = i+1 := single_level h hv
  rw [he] at hk
  exact hj (Nat.succ.inj hk)

theorem single_height (v : ↥L.nodes) (hv : v ∈ live (single h)) : v.val.1 ≤ i := by
  obtain ⟨x,hx,he⟩ := (live_iff _ _).mp hv
  have h₀ : Descends L x (.inr v) := (mem_filter.mp he).2
  exact Nat.le_of_succ_le_succ (h₀.bound.trans_eq (single_level h hx))

theorem single_covers (hs : S ⊆ V) : CoversLayer (single h) i V := by
  intro v hv
  obtain ⟨hl,he⟩ := mem_filter.mp hv
  obtain ⟨x,hx,hd⟩ := (live_iff _ _).mp hl
  have h₀ : Descends L x (.inr v) := (mem_filter.mp hd).2
  have hx' : x = .inr v := h₀.same ((single_level h hx).trans (congrArg Nat.succ he.symm))
  obtain ⟨z,_,hz⟩ := mem_image.mp hx
  have hu : z.val = v.val.2 := congrArg L.slot (hz.trans hx')
  rw [← hu]
  exact hs z.property

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
