module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Depth

/-! Select precisely the layers used by a component at the local depth bounds, deficit-mirror.md L12. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict

open Finset


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {g' W' B' : ℕ}

/-- The index map back to the parent layout is injective. Its inverse only
needs to select the original layer at the labels in the component. -/
structure Selection (A : Layout B f) (r : Fin n → Fin B) (D : Finset (Tag f n))
    (g' W' B' : ℕ) where
  layer : Fin B' ↪ Fin B
  index : Fin B → Fin B'
  depth : ∀ l, g' ≤ A.w (layer l) ∧ A.w (layer l) ≤ W'
  active : ∀ a ∈ D, layer (index (Position.layer A r a)) = Position.layer A r a

theorem select (hd : D.Nonempty)
    (hs : ∀ a ∈ D, g' ≤ Position.depth A r a ∧ Position.depth A r a ≤ W') :
    ∃ B', Nonempty (Selection A r D g' W' B') := by
  let U := D.image (Position.layer A r)
  obtain ⟨u,hu⟩ := hd.image (Position.layer A r)
  let layer := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let index := fun l => U.equivFin (if h : l ∈ U then ⟨l,h⟩ else ⟨u,hu⟩)
  refine ⟨#U,⟨⟨layer,index,fun l => ?_,fun a ha => ?_⟩⟩⟩
  · have h : layer l ∈ U := (U.equivFin.symm l).property
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    rw [← he]
    exact hs a ha
  · have h : Position.layer A r a ∈ U := mem_image_of_mem _ ha
    change (U.equivFin.symm (index _)).val = _
    rw [show index (Position.layer A r a) = U.equivFin ⟨_,h⟩ from
      congrArg U.equivFin (dite_eq_left h),Equiv.symm_apply_apply]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict
end
