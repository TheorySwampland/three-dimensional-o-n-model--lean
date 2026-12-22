module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Tuple

/-! Number the visits in a trail by the positions of its vertices.
An ordered tuple of positions gives one choice in the recursion
counting subsequences, with the order reversed on a backward trail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail
open Bridge.Orientation (leg)
open scoped Classical

variable {I : Type} [DecidableEq I] {m : ℕ} {t : List I} {x y : I} {j : ℕ}

def positions (x : I) : List I → Finset ℕ
  | [] => ∅
  | a::w => if a = x then insert 0 ((positions x w).image Nat.succ)
            else (positions x w).image Nat.succ

theorem card_positions (x : I) (t : List I) : (positions x t).card = t.count x := by
  induction t with
  | nil => simp [positions]
  | cons a t ih =>
    rw [positions,List.count_cons]
    by_cases h : a = x
    · simp [h,Finset.card_image_of_injective _ Nat.succ_injective,← ih]
    · simp [h,Finset.card_image_of_injective _ Nat.succ_injective,ih]

theorem mem_positions : j ∈ positions x t ↔ t[j]? = some x := by
  induction t generalizing j with
  | nil => simp [positions]
  | cons a t ih =>
    cases j with
    | zero => by_cases h : a = x <;> simp [positions,h]
    | succ j => by_cases h : a = x <;> simp [positions,h,ih]

theorem position_unique (hx : j ∈ positions x t) (hy : j ∈ positions y t) : x = y :=
  Option.some.inj ((mem_positions.mp hx).symm.trans (mem_positions.mp hy))

def ordered (X : Fin m → I) (t : List I) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun i => positions (X i) t).filter StrictMono

theorem mem_ordered {X : Fin m → I} {p : Fin m → ℕ} :
    p ∈ ordered X t ↔ (∀ i, p i ∈ positions (X i) t) ∧ StrictMono p := by
  rw [ordered, Finset.mem_filter, Fintype.mem_piFinset]

private theorem skip (X : Fin (m+1) → I) (a : I) (t : List I) :
    ((ordered X (a::t)).filter fun p => ¬ p 0 = 0).card ≤ (ordered X t).card := by
  have hp {p : Fin (m+1) → ℕ} (h : p ∈ (ordered X (a::t)).filter fun p => ¬ p 0 = 0)
      (i : Fin (m+1)) : 0 < p i := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact (Nat.pos_of_ne_zero h₂).trans_le ((mem_ordered.mp h₁).2.monotone (Fin.zero_le i))
  apply Finset.card_le_card_of_injOn (fun p i => p i - 1)
  · intro p h
    obtain ⟨hm,hs⟩ := mem_ordered.mp (Finset.mem_filter.mp h).1
    apply mem_ordered.mpr
    constructor
    · intro i
      have he := mem_positions.mp (hm i)
      rw [← Nat.succ_pred_eq_of_pos (hp h i), List.getElem?_cons_succ] at he
      exact mem_positions.mpr he
    · intro i j hij
      have := hs hij
      have := hp h i
      dsimp
      omega
  · intro p h q hq he
    funext i
    have hh : p i - 1 = q i - 1 := congrFun he i
    have := hp h i
    have := hp hq i
    omega

private theorem take_head (X : Fin (m+1) → I) (a : I) (t : List I) :
    ((ordered X (a::t)).filter fun p => p 0 = 0).card ≤
      if X 0 = a then (ordered (fun i => X i.succ) t).card else 0 := by
  let S := (ordered X (a::t)).filter fun p => p 0 = 0
  have hh {p : Fin (m+1) → ℕ} (h : p ∈ S) : X 0 = a := by
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp h
    have he := mem_positions.mp ((mem_ordered.mp hm).1 0)
    simpa only [hz,List.getElem?_cons_zero,Option.some.injEq] using he.symm
  have hp {p : Fin (m+1) → ℕ} (h : p ∈ S) (i : Fin m) : 0 < p i.succ :=
    (Nat.zero_le _).trans_lt ((mem_ordered.mp (Finset.mem_filter.mp h).1).2 (Fin.succ_pos i))
  split
  · apply Finset.card_le_card_of_injOn (fun p i => p i.succ - 1)
    · intro p h
      obtain ⟨hm,hs⟩ := mem_ordered.mp (Finset.mem_filter.mp h).1
      apply mem_ordered.mpr
      constructor
      · intro i
        have he := mem_positions.mp (hm i.succ)
        rw [← Nat.succ_pred_eq_of_pos (hp h i),List.getElem?_cons_succ] at he
        exact mem_positions.mpr he
      · intro i j hij
        have := hs (Fin.succ_lt_succ_iff.mpr hij)
        have := hp h i
        dsimp
        omega
    · intro p h q hq he
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp hq).2.symm
      · have hv : p i.succ - 1 = q i.succ - 1 := congrFun he i
        have := hp h i
        have := hp hq i
        omega
  · rename_i hn
    exact le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun _ h => hn (hh h)))

theorem ordered_bound (X : Fin m → I) (t : List I) :
    ((ordered X t).card : ℝ) ≤ ways (List.ofFn X) t := by
  induction t generalizing m with
  | nil =>
    cases m with
    | zero =>
      simp [ordered]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    | succ m =>
      have he : ordered X [] = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p h
        simpa [positions] using (mem_ordered.mp h).1 0
      simp [he,List.ofFn_succ]
  | cons a t ih =>
    cases m with
    | zero =>
      simp [ordered]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    | succ m =>
      have hk := Nat.cast_le (α := ℝ) |>.mpr (take_head X a t)
      have hs := Nat.cast_le (α := ℝ) |>.mpr (skip X a t)
      rw [← Finset.card_filter_add_card_filter_not (s := ordered X (a::t)) (fun p => p 0 = 0),
        Nat.cast_add]
      have he := hs.trans (ih X)
      rw [List.ofFn_succ] at he ⊢
      rw [ways_cons]
      refine add_le_add ?_ he
      split at hk
      · rename_i hx
        rw [leg,ite_eq_left hx,Int.cast_one,one_mul]
        exact hk.trans (ih _)
      · rename_i hx
        rw [leg,ite_eq_right hx,Int.cast_zero,zero_mul]
        rwa [Nat.cast_zero] at hk

theorem backward_bound (X : Fin m → I) (t : List I) :
    ((ordered (X ∘ Fin.rev) t).card : ℝ) ≤ ways (List.ofFn X).reverse t := by
  have he : (List.ofFn X).reverse = List.ofFn (X ∘ Fin.rev) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn,Function.comp_apply]
    congr 1
    ext
    simp [Fin.val_rev]
    omega
  rw [he]
  exact ordered_bound _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end
