module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Grid

/-! Counting reports in a short interval, including sites which drop out completely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset Endpoint

variable {V : Type} [DecidableEq V] {K m r j k l : ℕ} {site : Fin K → V} {x : V}

theorem full_iff :
    count site x k = count site x K ↔ ∀ i : Fin K, site i = x → i.val < k := by
  have h (i : Fin K) : i.val < K := i.isLt
  simp only [count,h,true_and]
  refine ⟨fun e i hi => ?_,fun he => congrArg Finset.card ?_⟩
  · have hs : ({i : Fin K | i.val < k ∧ site i = x} : Finset (Fin K)) = ({i : Fin K | site i = x} : Finset (Fin K)) :=
      eq_of_subset_of_card_le (fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩)
        e.ge
    have hi' : i ∈ ({i : Fin K | i.val < k ∧ site i = x} : Finset (Fin K)) := by
      rw [hs]
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
    exact (mem_filter.mp hi').2.1
  · ext i
    simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    exact he i

/-- Between adjacent cuts, no site disappears strictly after the leftmost step. -/
theorem remains (hm : count site x K = m) (hf : count site x k < m)
    (hc : ∀ u ∈ last site, k ≤ u.val → l ≤ u.val) : count site x l < m := by
  by_contra! h
  have h₁ : count site x l = count site x K := by
    refine le_antisymm ?_ (hm.trans_le h)
    exact card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _,i.isLt,(mem_filter.mp hi).2.2⟩
  have h₂ : ¬ ∀ i : Fin K, site i = x → i.val < k := fun h =>
    hf.ne ((full_iff.mpr h).trans hm)
  push Not at h₂
  obtain ⟨j,hj,hk⟩ := h₂
  let E : Finset (Fin K) := {u | site u = x}
  have hj' : j ∈ E := mem_filter.mpr ⟨mem_univ _,hj⟩
  let u := E.max' ⟨j,hj'⟩
  have hu : u ∈ E := max'_mem _ _
  have he := (mem_filter.mp hu).2
  have hu' : u ∈ last site := mem_filter.mpr ⟨mem_univ _,fun i hi =>
    le_max' E _ (mem_filter.mpr ⟨mem_univ _,hi.trans he⟩)⟩
  exact (full_iff.mp h₁ u he).not_ge (hc u hu' (hk.trans (Fin.le_def.mp (le_max' E _ hj'))))

theorem count_between (site : Fin K → V) (x : V) (k l : ℕ) :
    count site x l ≤ count site x k + (l-k) := by
  let f := fun i : Fin K => i.val
  rw [count,count,← card_image_of_injective _ (show Function.Injective f from Fin.val_injective),
    ← card_image_of_injective {i : Fin K | i.val < k ∧ site i = x}
      (show Function.Injective f from Fin.val_injective),← Nat.card_Ico]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hl,hx⟩ := (mem_filter.mp hi).2
  by_cases hk : i.val < k
  · exact mem_union_left _ (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hk,hx⟩))
  · exact mem_union_right _ (mem_Ico.mpr ⟨not_lt.mp hk,hl⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
