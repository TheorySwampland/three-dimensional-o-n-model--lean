module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach

/-! For each selected set of objects take the entire region reached
from the old cells. Maximality excludes all remaining contacts and
attachment gives uniqueness, including the case of no roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {I : Type} {E : I → Finset I} {S R T V W : Finset I}

def free (E : I → Finset I) (R S V : Finset I) : Finset I :=
  S.filter fun x => x ∉ R ∧ x ∉ V ∧ ∀ y ∈ V, x ∉ E y

private theorem attach_insert (h : Attached E R V) {x : I}
    (hx : x ∈ R ∨ ∃ i ∈ V, x ∈ E i) : Attached E R (insert x V) := by
  intro U hu hn
  by_cases he : (U ∩ V).Nonempty
  · obtain ⟨y,hy,h₀⟩ := h _ inter_subset_right he
    refine ⟨y,(mem_inter.mp hy).1,h₀.imp_right ?_⟩
    rintro ⟨i,hi,ho,h₁⟩
    exact ⟨i,mem_insert_of_mem hi,fun hj => ho (mem_inter.mpr ⟨hj,hi⟩),h₁⟩
  have hd : ∀ i ∈ V, i ∉ U := fun i hi hj => he ⟨i,mem_inter.mpr ⟨hj,hi⟩⟩
  obtain ⟨i,hi⟩ := hn
  have hix : i = x := (mem_insert.mp (hu hi)).resolve_right fun h => hd i h hi
  subst x
  refine ⟨i,hi,hx.imp_right ?_⟩
  rintro ⟨j,hj,he⟩
  exact ⟨j,mem_insert_of_mem hj,hd j hj,he⟩

theorem exists_component (E : I → Finset I) (R : Finset I) (h : T ⊆ S) :
    ∃ V ⊆ T, Attached E R V ∧ T \ V ⊆ free E R S V := by
  have h₀ : Attached E R ∅ := fun _ hu hn => (hn.ne_empty (subset_empty.mp hu)).elim
  obtain ⟨V,hv,hm⟩ := exists_max_image (T.powerset.filter (Attached E R)) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h₀⟩⟩
  obtain ⟨ht,ha⟩ := mem_filter.mp hv
  have hV := mem_powerset.mp ht
  refine ⟨V,hV,ha,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have he : ¬ (x ∈ R ∨ ∃ i ∈ V, x ∈ E i) := by
    intro hc
    exact (card_lt_card (ssubset_insert hx')).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hV),attach_insert ha hc⟩))
  exact mem_filter.mpr ⟨h hx,fun hr => he (.inl hr),hx',
    fun i hi h₁ => he (.inr ⟨i,hi,h₁⟩)⟩

theorem contains (h : Attached E R W) (hs : W ⊆ T) (hv : T \ V ⊆ free E R S V) :
    W ⊆ V := by
  intro i hi
  by_contra ho
  obtain ⟨x,hx,ha⟩ := h (W \ V) sdiff_subset ⟨i,mem_sdiff.mpr ⟨hi,ho⟩⟩
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨_,hr,_,he⟩ := mem_filter.mp (hv (mem_sdiff.mpr ⟨hs hx,hx'⟩))
  rcases ha with hr'|⟨y,hy,hy',ha⟩
  · exact hr hr'
  exact he y (Classical.byContradiction fun h => hy' (mem_sdiff.mpr ⟨hy,h⟩)) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
