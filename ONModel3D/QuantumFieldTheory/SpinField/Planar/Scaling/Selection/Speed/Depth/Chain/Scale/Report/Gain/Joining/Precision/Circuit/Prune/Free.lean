module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Selection

/-! The complement of the fee set consists exactly of the old free letters and this layer's new untouched stops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset
open Roster (Words)
open scoped Classical

variable {ι C : Type} {X T R : Finset Site} (h : Division X T R)
    (E : Finset (Finset Site))
set_option maxHeartbeats 700000

variable [Fintype ι] [DecidableEq ι] (G : Finset ι)

theorem Division.fixed_only (i : ↥T) : h.fixedIndex E ι i ∈ h.charged E G :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem Division.free_only (i : ↥R) : h.freeIndex E ι i ∉ h.charged E G :=
  fun hi => disjoint_left.mp h.apart ((h.charged_letter E G _).mp hi) i.property

omit [Fintype ι] [DecidableEq ι] in
theorem Division.either (i : ↥X) :
    (∃ j : ↥T, Sum.inr (.inr i) = h.fixedIndex E ι j) ∨
    (∃ j : ↥R, Sum.inr (.inr i) = h.freeIndex E ι j) := by
  have hi : i.val ∈ T ∪ R := h.union ▸ i.property
  rcases mem_union.mp hi with ht | hr
  · exact Or.inl ⟨⟨_,ht⟩,rfl⟩
  exact Or.inr ⟨⟨_,hr⟩,rfl⟩

theorem Division.unpaid :
    (h.charged E G)ᶜ = G.image Sum.inl ∪ univ.image (h.freeIndex E ι) := by
  ext i
  rw [mem_compl,mem_union]
  refine ⟨?_,?_⟩
  · intro hi
    rcases i with i|i|i
    · exact Or.inl (mem_image_of_mem _ (not_not.mp (mt (h.charged_old E G i).mpr hi)))
    · exact (hi (h.charged_group E G i)).elim
    rcases h.either (ι := ι) E i with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact (hi (hj.symm ▸ h.fixed_only E G j)).elim
    exact Or.inr (mem_image.mpr ⟨j,mem_univ _,hj.symm⟩)
  rintro (hi|hi)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact fun hm => (h.charged_old E G j).mp hm hj
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact h.free_only E G j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
