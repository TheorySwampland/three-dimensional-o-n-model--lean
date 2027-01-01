module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Portion

/-! A child of a contracted parent is absent from the remaining
test. This property also holds when the set of contracted parents
is empty. -/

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

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {S : Finset ↥L.nodes}

theorem rest_uses (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i k => Disjoint (below L i) (below L k))
    (hs : S ⊆ layer A (j+1)) : Ordered.Uses (children S)ᶜ (rest q K ha g j S) := by
  unfold rest
  apply front
  · rintro ⟨⟨_|l,y⟩,hy⟩ hi x z he
    · rfl
    refine congrArg (K l y) (funext fun d => he ⟨(l,L.down l y d),L.closed l y hy d⟩
      (mem_union_right _ (mem_compl.mpr ?_)))
    intro hh
    obtain ⟨i,h₁,e,h₂⟩ := (mem_filter.mp hh).2
    exact (mem_sdiff.mp hi).2 ((mother_unique hl
      (show daughter L i e = daughter L ⟨(l+1,y),hy⟩ d from h₂)) ▸ h₁)
  intro x y he
  refine congrArg g (funext fun i => he _ (mem_union_right _ (mem_compl.mpr ?_)))
  intro hh
  obtain ⟨a,h₁,e,h₂⟩ := (mem_filter.mp hh).2
  refine child_off hd (mem_filter.mp (hs h₁)).1 e ?_
  rw [h₂,← (ha i.val i.property).choose_spec]
  exact i.property

theorem portion_eq (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i k => Disjoint (below L i) (below L k))
    (hs : S ⊆ layer A (j+1)) {x y : ↥L.nodes → B}
    (h : ∀ i ∉ children S, x i = y i) :
    later q K ha g j x =
      (channels q K S x).mean (rest q K ha g j S ∘ plug S y) := by
  rw [portion q K ha g hs]
  refine congrArg _ (funext fun z => rest_uses q K ha g hl hd hs _ _ ?_)
  intro i hi
  by_cases hh : i ∈ S
  · simp only [plug,hh,dite_true]
  rw [plug_outside _ hh,plug_outside _ hh,h i (mem_compl.mp hi)]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
