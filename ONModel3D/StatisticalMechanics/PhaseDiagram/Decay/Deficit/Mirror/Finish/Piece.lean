module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Bound

/-! Disjoint families of endpoint sets and their refinements to ordinary moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish

open Finset

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {A B : Finset (Finset ι)} {D : Finset ι}

def active (A : Finset (Finset ι)) := A.biUnion id

structure Pieces (A : Finset (Finset ι)) : Prop where
  disjoint : (A : Set (Finset ι)).PairwiseDisjoint id
  nonempty : ∀ C ∈ A, C.Nonempty

theorem mem_active {i : ι} : i ∈ active A ↔ ∃ C ∈ A, i ∈ C := mem_biUnion

theorem active_union (A B : Finset (Finset ι)) : active (A ∪ B) = active A ∪ active B := by
  ext i
  simp only [mem_union, mem_active]
  constructor
  · rintro ⟨C, hC, hi⟩
    rcases hC with hC | hC
    · exact .inl ⟨C,hC,hi⟩
    · exact .inr ⟨C,hC,hi⟩
  · rintro (⟨C,hC,hi⟩ | ⟨C,hC,hi⟩)
    · exact ⟨C,.inl hC,hi⟩
    · exact ⟨C,.inr hC,hi⟩

theorem active_insert (D : Finset ι) (A : Finset (Finset ι)) :
    active (insert D A) = D ∪ active A := by
  ext i
  simp [mem_active]

theorem active_empty : active (∅ : Finset (Finset ι)) = ∅ := by simp [active]

theorem active_parts (π : Finpartition D) : active π.parts = D := π.biUnion_parts

theorem subset_active (h : D ∈ A) : D ⊆ active A := fun _ hi => mem_active.2 ⟨D,h,hi⟩

omit [DecidableEq ι] in
theorem Pieces.empty : Pieces (∅ : Finset (Finset ι)) := ⟨by simp, by simp⟩

theorem Pieces.parts (π : Finpartition D) : Pieces π.parts :=
  ⟨π.supIndep.pairwiseDisjoint, fun _ h => π.nonempty_of_mem_parts h⟩

omit [DecidableEq ι] in
theorem Pieces.subset (h : Pieces A) (hb : B ⊆ A) : Pieces B :=
  ⟨fun _ h₁ _ h₂ => h.disjoint (hb h₁) (hb h₂), fun _ h₁ => h.nonempty _ (hb h₁)⟩

theorem Pieces.fresh (h : Pieces (insert D A)) (hd : D ∉ A) : Disjoint D (active A) := by
  refine disjoint_left.2 fun i hi ht => ?_
  obtain ⟨C,hC,hi'⟩ := mem_active.1 ht
  exact disjoint_left.1 (h.disjoint (mem_insert_self D A) (mem_insert_of_mem hC)
    (ne_of_mem_of_not_mem hC hd).symm) hi hi'

theorem Pieces.disjoint_of_active (h : Pieces A) (hab : Disjoint (active A) (active B)) :
    Disjoint A B := by
  refine disjoint_left.2 fun D ha hb => ?_
  obtain ⟨i,hi⟩ := h.nonempty D ha
  exact disjoint_left.1 hab (subset_active ha hi) (subset_active hb hi)

theorem Pieces.union (h : Pieces A) (h' : Pieces B) (hab : Disjoint (active A) (active B)) :
    Pieces (A ∪ B) := by
  constructor
  · intro C hC D hD hne
    rcases mem_union.1 hC with hc | hc <;> rcases mem_union.1 hD with hd | hd
    · exact h.disjoint hc hd hne
    · exact hab.mono (subset_active hc) (subset_active hd)
    · exact hab.symm.mono (subset_active hc) (subset_active hd)
    · exact h'.disjoint hc hd hne
  · intro C hC
    exact (mem_union.1 hC).elim (h.nonempty _) (h'.nonempty _)

theorem Pieces.card (h : Pieces A) : #(active A) = ∑ C ∈ A, #C :=
  card_biUnion h.disjoint

theorem Pieces.prod (h : Pieces A) (f : ι → ℝ) :
    ∏ i ∈ active A, f i = ∏ C ∈ A, ∏ i ∈ C, f i :=
  prod_biUnion h.disjoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish
end
