module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.State
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Products over the blocks of the successors, and the branch weight of lemma 6 of
research/phase-diagram/work/deficit-merge.md: at a close pair the weights of all
successors add up to at most the weight of the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset

variable {ι : Type} [DecidableEq ι] {K : Frame ι} {j : ℕ} {s : State ι} {C U : Finset (Option ι)}
  {f g : ι}

/-- A nonempty part of a block is no other block. -/
theorem Family.notMem {D : Finset (Finset (Option ι))} (h : Family D) (hC : C ∈ D) (hU : U ⊆ C)
    (n : U.Nonempty) : U ∉ D.erase C := fun k => by
  obtain ⟨i, hi⟩ := n
  exact disjoint_left.1 (h.disjoint hC (mem_erase.1 k).2 (mem_erase.1 k).1.symm) (hU hi) hi

theorem Close.rest_card (c : Close K j s C f g) : #(State.rest C f g) + 2 = #C :=
  card_rest c.left c.right c.ne

theorem Close.erase_nonempty (c : Close K j s C f g) : (C.erase (some f)).Nonempty :=
  ⟨some g, mem_erase.2 ⟨fun e => c.ne (Option.some.inj e).symm, c.right⟩⟩

theorem Close.left_notMem (hU : U ∈ State.parts C f g) : some f ∉ U := fun k =>
  (mem_rest.1 ((mem_parts.1 hU).2.2 k)).2.1 rfl

theorem Close.right_notMem (_hU : U ∈ State.parts C f g) : some g ∉ State.rest C f g \ U :=
  fun k => (mem_rest.1 (mem_sdiff.1 k).1).1 rfl

theorem Close.left_subset (c : Close K j s C f g) (hU : U ∈ State.parts C f g) :
    insert (some f) U ⊆ C :=
  insert_subset c.left ((mem_parts.1 hU).2.2.trans (rest_subset C f g))

theorem Close.right_subset (c : Close K j s C f g) :
    insert (some g) (State.rest C f g \ U) ⊆ C :=
  insert_subset c.right (sdiff_subset.trans (rest_subset C f g))

theorem Close.disjoint (c : Close K j s C f g) (hU : U ∈ State.parts C f g) :
    Disjoint (insert (some f) U) (insert (some g) (State.rest C f g \ U)) := by
  rw [disjoint_left]
  intro k hk hk'
  rcases mem_insert.1 hk with rfl | hk <;> rcases mem_insert.1 hk' with hk' | hk'
  · exact c.ne (Option.some.inj hk')
  · exact (mem_rest.1 (mem_sdiff.1 hk').1).2.1 rfl
  · subst hk'; exact (mem_rest.1 ((mem_parts.1 hU).2.2 hk)).1 rfl
  · exact (mem_sdiff.1 hk').2 hk

theorem Close.union (c : Close K j s C f g) (hU : U ∈ State.parts C f g) :
    insert (some f) U ∪ insert (some g) (State.rest C f g \ U) = C := by
  rw [insert_union, union_insert, union_sdiff_of_subset (mem_parts.1 hU).2.2,
    insert_rest c.left c.right c.ne]

section Product

variable {M : Type*} [CommMonoid M] (φ : Finset (Option ι) → M)

@[to_additive]
theorem prod_block (c : Close K j s C f g) :
    ∏ B ∈ s.blocks, φ B = φ C * ∏ B ∈ s.blocks.erase C, φ B :=
  (mul_prod_erase _ _ c.mem).symm

@[to_additive]
theorem prod_merge (hs : Family s.blocks) (c : Close K j s C f g) :
    ∏ B ∈ (s.merge j C f).blocks, φ B =
      φ (C.erase (some f)) * ∏ B ∈ s.blocks.erase C, φ B :=
  prod_insert (hs.notMem c.mem (erase_subset _ _) c.erase_nonempty)

@[to_additive]
theorem prod_split (hs : Family s.blocks) (c : Close K j s C f g) (hU : U ∈ State.parts C f g) :
    ∏ B ∈ (s.split j C f g U).blocks, φ B =
      φ (insert (some f) U) * (φ (insert (some g) (State.rest C f g \ U)) *
        ∏ B ∈ s.blocks.erase C, φ B) := by
  have h1 := hs.notMem c.mem (c.right_subset (U := U)) (insert_nonempty _ _)
  have h2 := hs.notMem c.mem (c.left_subset hU) (insert_nonempty _ _)
  rw [State.split, prod_insert, prod_insert h1]
  rw [mem_insert, not_or]
  refine ⟨fun e => ?_, h2⟩
  have := c.disjoint hU
  rw [e, disjoint_self_iff_empty] at this
  exact (insert_nonempty _ _).ne_empty this

end Product

theorem order_last (c : Close K j s C f g) : order (s.last j C) + 1 ≤ order s := by
  have := sum_block (fun B => #B - 1) c
  have := c.rest_card
  simp only [order, State.last] at *
  omega

theorem order_merge (hs : Family s.blocks) (c : Close K j s C f g) :
    order (s.merge j C f) + 1 = order s := by
  have h1 := sum_block (fun B => #B - 1) c
  have h2 := sum_merge (fun B => #B - 1) hs c
  have h3 := c.rest_card
  have h4 := card_erase_add_one c.left
  simp only [order] at *
  omega

theorem order_split (hs : Family s.blocks) (c : Close K j s C f g) (hU : U ∈ State.parts C f g) :
    order (s.split j C f g U) + 1 = order s := by
  have h1 := sum_block (fun B => #B - 1) c
  have h2 := sum_split (fun B => #B - 1) hs c hU
  have h3 := c.rest_card
  have h4 := card_sdiff_add_card_eq_card (mem_parts.1 hU).2.2
  rw [card_insert_of_notMem (Close.left_notMem hU),
    card_insert_of_notMem (Close.right_notMem hU)] at h2
  simp only [order] at *
  omega

omit [DecidableEq ι] in
theorem branch_pos (s : State ι) : 1 ≤ branch s :=
  Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)

theorem branch_last (c : Close K j s C f g) (h : State.rest C f g = ∅) :
    branch (s.last j C) ≤ branch s := by
  have h1 := prod_block (fun B => (#B - 1).factorial) c
  have h2 := c.rest_card
  rw [h, card_empty] at h2
  rw [← h2] at h1
  simp only [branch, State.last] at *
  simp [h1]

/-- The number of all splittings of a set with `n` elements in two nonempty parts, with the
weights of the parts. -/
theorem sum_parts_le (J : Finset (Option ι)) (hJ : J ≠ ∅) :
    ∑ U ∈ (J.powerset.erase ∅).erase J, (#U).factorial * (#(J \ U)).factorial + (#J).factorial ≤
      #J * (#J).factorial := by
  have h1 : ∑ U ∈ J.powerset, (#U).factorial * (#(J \ U)).factorial =
      (#J + 1) * (#J).factorial := by
    rw [sum_powerset]
    have (k) (hk : k ∈ range (#J + 1)) : ∑ U ∈ powersetCard k J,
        (#U).factorial * (#(J \ U)).factorial = (#J).factorial := by
      have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [← Nat.choose_mul_factorial_mul_factorial hk', ← card_powersetCard, mul_assoc,
        ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun U hU => ?_
      obtain ⟨hU, h⟩ := mem_powersetCard.1 hU
      rw [card_sdiff_of_subset hU, h]
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]
  have h2 := add_sum_erase J.powerset (fun U => (#U).factorial * (#(J \ U)).factorial)
    (empty_mem_powerset J)
  have h3 := add_sum_erase (J.powerset.erase ∅) (fun U => (#U).factorial * (#(J \ U)).factorial)
    (mem_erase.2 ⟨hJ, mem_powerset_self J⟩)
  simp only [card_empty, sdiff_empty, sdiff_self, bot_eq_empty, Nat.factorial_zero, one_mul,
    mul_one] at h2 h3
  rw [add_mul, one_mul] at h1
  omega

/-- The branch weights of the merged and of the split states. -/
theorem branch_sum (hs : Family s.blocks) (c : Close K j s C f g) (h : State.rest C f g ≠ ∅) :
    branch (s.merge j C f) + ∑ U ∈ State.parts C f g, branch (s.split j C f g U) ≤ branch s := by
  set Q := ∏ B ∈ s.blocks.erase C, (#B - 1).factorial
  have h0 := c.rest_card
  have h1 : branch s = (#(State.rest C f g) + 1).factorial * Q := by
    rw [branch, prod_block _ c, ← h0]; rfl
  have h2 : branch (s.merge j C f) = (#(State.rest C f g)).factorial * Q := by
    have := card_erase_add_one c.left
    rw [branch, prod_merge _ hs c, show #(C.erase (some f)) - 1 = #(State.rest C f g) by omega]
  have h3 (U) (hU : U ∈ State.parts C f g) : branch (s.split j C f g U) =
      ((#U).factorial * (#(State.rest C f g \ U)).factorial) * Q := by
    rw [branch, prod_split _ hs c hU, card_insert_of_notMem (Close.left_notMem hU),
      card_insert_of_notMem (Close.right_notMem hU), mul_assoc]
    rfl
  rw [sum_congr rfl h3, ← sum_mul, h1, h2, ← add_mul]
  refine Nat.mul_le_mul_right _ ?_
  have := sum_parts_le _ h
  rw [Nat.factorial_succ, add_mul, one_mul]
  unfold State.parts
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
