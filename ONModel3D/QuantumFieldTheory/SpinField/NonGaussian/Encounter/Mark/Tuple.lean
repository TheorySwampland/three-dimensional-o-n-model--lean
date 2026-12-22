module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Sample

/-! An ordered chain of distinct marks is paid for by the two
orientation orders on the second trail. At every selected site the
two position choices come from the same local mark. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail

variable {I : Type} [DecidableEq I] [Fintype I] {m : ℕ} {t u : List I} {q : I → Choice}

private theorem orders (X : Fin m → I) (hq : q ∈ outcomes t u)
    (h : ∀ i, q (X i) ≠ none) (hf : StrictMono (first q ∘ X))
    (hg : StrictMono (second q ∘ X) ∨ StrictAnti (second q ∘ X)) :
    1 ≤ selections X t u X id q + selections X t u (X ∘ Fin.rev) Fin.rev q := by
  have hp := mem_ordered.mpr ⟨fun i => (at_visit hq (h i)).1, hf⟩
  rcases hg with hm|hm
  · have hr := mem_ordered.mpr ⟨fun i => (at_visit hq (h i)).2,hm⟩
    exact (selections_one (π := id) hp hr (fun i => specified (h i))).trans
      (le_add_of_nonneg_right (selections_nonneg _ _ _ _ _ _))
  · have hr : (second q ∘ X) ∘ Fin.rev ∈ ordered (X ∘ Fin.rev) u := by
      apply mem_ordered.mpr
      exact ⟨fun i => (at_visit hq (h i.rev)).2,
        fun _ _ hij => hm (Fin.rev_lt_rev.mpr hij)⟩
    refine le_trans ?_ (le_add_of_nonneg_left (selections_nonneg _ _ _ _ _ _))
    refine selections_one hp hr (π := Fin.rev) fun i => ?_
    simpa only [Function.comp_apply,Fin.rev_rev] using specified (h i)

theorem chain_le (loc : I ↪ Site) (e : Fin 4 → Site) (l : ℕ) (X : Fin m → I)
    (hq : q ∈ outcomes t u) :
    chain l (loc ∘ X) (report loc e t u q) ≤
      selections X t u X id q + selections X t u (X ∘ Fin.rev) Fin.rev q := by
  rw [chain]
  split
  · rename_i ht
    have hp (i) : q (X i) ≠ none := (report_mem loc e hq _).mp (ht.1 i)
    have ho := ht.2.2.2
    have he (f : I → ℕ) : lift loc f ∘ (loc ∘ X) = f ∘ X := by
      funext i
      exact lift_apply _ _ _
    change Ordered (lift loc (first q)) (lift loc (second q)) (loc ∘ X) at ho
    rw [Ordered, he, he] at ho
    exact orders X hq hp ho.1 ho.2
  · exact add_nonneg (selections_nonneg _ _ _ _ _ _) (selections_nonneg _ _ _ _ _ _)

theorem observe_chain (loc : I ↪ Site) (e : Fin 4 → Site) {n : I → ℕ}
    (h : Fits n t u) (l : ℕ) {X : Fin m → I} (hx : Function.Injective X) :
    observe loc e n (chain l (loc ∘ X)) t u ≤
      (∏ i, chance (n (X i))) * (ways (List.ofFn X) t * ways (List.ofFn X) u) +
      (∏ i, chance (n (X i))) * (ways (List.ofFn X) t * ways (List.ofFn X).reverse u) := by
  unfold observe
  refine (average_mono h (fun _ hq => chain_le loc e l X hq)).trans ?_
  rw [average_add]
  exact add_le_add (average_selections n t u hx X id (ordered_bound _ _))
    (average_selections n t u hx _ Fin.rev (backward_bound X u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
