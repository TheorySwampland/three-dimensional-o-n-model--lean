module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact

/-! Replace every selected object by its actual support sites.
The supports may overlap. A cut meeting just part of one object
has an internal contact. Every other cut descends to a cut of the
objects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

variable {X I M : Type} {S V R : Finset I} {E : I → Finset I} {U : I → Finset X}

def LinkedSites (E : X → Finset X) (W : Finset X) : Prop :=
  ∀ A ⊆ W, A.Nonempty → A ≠ W → ∃ x ∈ A, ∃ y ∈ W, y ∉ A ∧ x ∈ E y

theorem Attached.sites {P : Finset X} {F : X → Finset X}
    (h : Attached E R V)
    (hi : ∀ i ∈ V, LinkedSites F (U i))
    (hr : ∀ i ∈ V, i ∈ R → ∃ x ∈ U i, x ∈ P)
    (he : ∀ i ∈ V, ∀ j ∈ V, j ∈ E i → ∃ x ∈ U j, ∃ y ∈ U i, x ∈ F y) :
    Attached F P (V.biUnion U) := by
  intro A ha hn
  let T := V.filter fun i => (A ∩ U i).Nonempty
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp (ha hx)
    exact ⟨i,mem_filter.mpr ⟨hi,x,mem_inter.mpr ⟨hx,hu⟩⟩⟩
  obtain ⟨j,hj,hb⟩ := h T (filter_subset _ _) ht
  obtain ⟨hv,hn'⟩ := mem_filter.mp hj
  by_cases hc : A ∩ U j = U j
  · have hu : U j ⊆ A := fun x hx => (mem_inter.mp (show x ∈ A ∩ U j by rw [hc]; exact hx)).1
    rcases hb with hr'|⟨i,hv',ht',he'⟩
    · obtain ⟨x,hx,hp⟩ := hr j hv hr'
      exact ⟨x,hu hx,Or.inl hp⟩
    obtain ⟨x,hx,y,hy,hf⟩ := he i hv' j hv he'
    exact ⟨x,hu hx,Or.inr ⟨y,mem_biUnion.mpr ⟨i,hv',hy⟩,
      fun hm => ht' (mem_filter.mpr ⟨hv',y,mem_inter.mpr ⟨hm,hy⟩⟩),hf⟩⟩
  obtain ⟨x,hx,y,hy,hm,hf⟩ := hi j hv _ inter_subset_right hn' hc
  exact ⟨x,(mem_inter.mp hx).1,Or.inr ⟨y,mem_biUnion.mpr ⟨j,hv,hy⟩,
    fun h => hm (mem_inter.mpr ⟨h,hy⟩),hf⟩⟩

theorem Attached.map_sites {P : Finset M} {F : M → Finset M}
    (h : Attached E R V) (g : I → M)
    (hr : ∀ i ∈ V, i ∈ R → g i ∈ P)
    (he : ∀ i ∈ V, ∀ j ∈ V, j ∈ E i → g j ∈ F (g i)) :
    Attached F P (V.image g) := by
  intro A ha hn
  let T := V.filter fun i => g i ∈ A
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ha hx)
    exact ⟨i,mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨i,hi,hx⟩ := h T (filter_subset _ _) ht
  obtain ⟨hv,hg⟩ := mem_filter.mp hi
  refine ⟨g i,hg,?_⟩
  rcases hx with h|⟨j,hj,hn,h⟩
  · exact Or.inl (hr i hv h)
  exact Or.inr ⟨g j,mem_image_of_mem _ hj,fun h => hn (mem_filter.mpr ⟨hj,h⟩),he j hj i hv h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
