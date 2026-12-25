module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Law
public import Mathlib.Algebra.Order.Chebyshev

/-! A given positive label of one table changes places with a label of the other,
large-charge/labelexchange.md (4). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

variable {Λ : Type*} {T : Multiset Λ → Multiset Λ → ℝ}

/-- The squared form of the exchange of one element. -/
theorem Law.exchange (h : Law T) {L : Type*} [Fintype L] [DecidableEq L] {D E : Multiset Λ}
    (g : L → Λ) (s : L → Bool) {k : ℕ}
    (hk : D.card + k = E.card + (Finset.univ.filter fun l => s l = false).card)
    {A B : Finset L} {i : L} (hA : A.card = k) (hB : B.card = k) (hAB : Disjoint A B)
    (hi : i ∈ A) :
    select T D E g s A * select T D E g s B ≤ k * 4 ^ (k - 2) * ∑ j ∈ B,
      select T D E g s (insert j (A.erase i)) * select T D E g s (insert i (B.erase j)) := by
  have nn : ∀ S, 0 ≤ select T D E g s S := fun S => h.nonneg _ _
  have e := (h.quadruple D E g s).exchange (h.select_pos g s hk) k (i := i) hA hB
    (by rw [Finset.sdiff_eq_self_of_disjoint hAB, hA])
    (by rwa [Finset.sdiff_eq_self_of_disjoint hAB])
  rw [Finset.sdiff_eq_self_of_disjoint hAB.symm] at e
  have q := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) e 2
  simp only [← Real.sqrt_mul (nn _)] at q
  rw [Real.sq_sqrt (mul_nonneg (nn _) (nn _)), mul_pow, ← pow_mul, mul_comm (k - 2), pow_mul] at q
  refine q.trans ?_
  have c := sq_sum_le_card_mul_sum_sq (s := B) (f := fun j =>
    √(select T D E g s (insert j (A.erase i)) * select T D E g s (insert i (B.erase j))))
  simp only [Real.sq_sqrt (mul_nonneg (nn _) (nn _)), hB] at c
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans_eq ?_
  norm_num
  ring

/-- The multiset of the values of a finite family. -/
def total {α : Type*} [Fintype α] (f : α → Λ) : Multiset Λ := ∑ y, {f y}

theorem sum_single {α : Type*} [Fintype α] (f : α → Λ) :
    ∑ y, ({f y} : Multiset Λ) = total f := rfl

theorem sum_remove {α : Type*} [Fintype α] [DecidableEq α] (f : α → Λ) (p : α → Prop)
    [DecidablePred p] {j : α} (hj : p j) :
    ∑ y, (if p y then ({f y} : Multiset Λ) else 0) =
      f j ::ₘ ∑ y, if p y ∧ y ≠ j then {f y} else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left hj, Multiset.singleton_add,
    ← Finset.add_sum_erase (a := j) _ (fun y => if p y ∧ y ≠ j then ({f y} : Multiset Λ) else 0)
      (Finset.mem_univ j)]
  simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  simp [Finset.ne_of_mem_erase hy]

theorem sum_erase [DecidableEq Λ] {α : Type*} [Fintype α] [DecidableEq α] (f : α → Λ) (j : α) :
    ∑ y, (if y = j then 0 else ({f y} : Multiset Λ)) = (total f).erase (f j) := by
  have e := sum_remove f (fun _ => True) (j := j) trivial
  simp only [ite_true, true_and, ne_eq, ite_not] at e
  rw [← sum_single, e, Multiset.erase_cons_head]

/-- The exchange for labels indexed by finite types. -/
theorem Law.family [DecidableEq Λ] (h : Law T) {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {D E : Multiset Λ} (p : α → Λ) (m : β → Λ) (p' : γ → Λ) (m' : δ → Λ)
    (b1 : D.card + Fintype.card α = E.card + Fintype.card β)
    (b2 : D.card + Fintype.card γ = E.card + Fintype.card δ) (i : α) :
    T (D + total p) (E + total m) * T (D + total p') (E + total m') ≤
      ↑(Fintype.card α + Fintype.card δ) * 4 ^ (Fintype.card α + Fintype.card δ - 2) *
      (∑ y, T (D + (total p).erase (p i)) (E + (total m).erase (m y)) *
          T (D + p i ::ₘ total p') (E + m y ::ₘ total m') +
        ∑ y, T (D + p' y ::ₘ (total p).erase (p i)) (E + total m) *
          T (D + p i ::ₘ (total p').erase (p' y)) (E + total m')) := by
  let g : (α ⊕ δ) ⊕ (γ ⊕ β) → Λ := Sum.elim (Sum.elim p m') (Sum.elim p' m)
  let s : (α ⊕ δ) ⊕ (γ ⊕ β) → Bool :=
    Sum.elim (Sum.elim (fun _ => true) fun _ => false) (Sum.elim (fun _ => true) fun _ => false)
  let A : Finset ((α ⊕ δ) ⊕ (γ ⊕ β)) := Finset.univ.disjSum ∅
  let B : Finset ((α ⊕ δ) ⊕ (γ ⊕ β)) := (∅ : Finset (α ⊕ δ)).disjSum Finset.univ
  have c0 : (Finset.univ.filter fun l => s l = false).card =
      Fintype.card δ + Fintype.card β := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [s]
  have cA : A.card = Fintype.card α + Fintype.card δ := by simp [A]
  have cB : B.card = Fintype.card α + Fintype.card δ := by simp [B]; omega
  have hAB : Disjoint A B := by simp [A, B, Finset.disjoint_left]
  have e := h.exchange (D := D) (E := E) g s (k := Fintype.card α + Fintype.card δ) (by omega)
    cA cB hAB (i := Sum.inl (Sum.inl i)) (by simp [A])
  have e1 : select T D E g s A = T (D + total p) (E + total m) := by
    simp [select, Fintype.sum_sum_type, g, s, A, sum_single, add_comm]
  have e2 : select T D E g s B = T (D + total p') (E + total m') := by
    simp [select, Fintype.sum_sum_type, g, s, B, sum_single, add_comm]
  have e3 : ∀ y, select T D E g s (insert (Sum.inr (Sum.inr y))
      (A.erase (Sum.inl (Sum.inl i)))) =
      T (D + (total p).erase (p i)) (E + (total m).erase (m y)) := fun y => by
    simp [select, Fintype.sum_sum_type, g, s, A, sum_erase, add_comm]
  have e4 : ∀ y, select T D E g s (insert (Sum.inl (Sum.inl i))
      (B.erase (Sum.inr (Sum.inr y)))) =
      T (D + p i ::ₘ total p') (E + m y ::ₘ total m') := fun y => by
    simp [select, Fintype.sum_sum_type, g, s, B, sum_single, add_comm]
  have e5 : ∀ y, select T D E g s (insert (Sum.inr (Sum.inl y))
      (A.erase (Sum.inl (Sum.inl i)))) =
      T (D + p' y ::ₘ (total p).erase (p i)) (E + total m) := fun y => by
    simp [select, Fintype.sum_sum_type, g, s, A, sum_erase, sum_single, add_comm]
  have e6 : ∀ y, select T D E g s (insert (Sum.inl (Sum.inl i))
      (B.erase (Sum.inr (Sum.inl y)))) =
      T (D + p i ::ₘ (total p').erase (p' y)) (E + total m') := fun y => by
    simp [select, Fintype.sum_sum_type, g, s, B, sum_erase, sum_single, add_comm]
  rw [e1, e2, Finset.sum_disjSum, Finset.sum_empty, zero_add, Fintype.sum_sum_type] at e
  simp only [e3, e4, e5, e6] at e
  rwa [add_comm (∑ y : β, _)]

variable [DecidableEq Λ]

theorem total_coe (m : Multiset Λ) : total (fun y : m.ToType => (y : Λ)) = m := by
  have e := congrArg Multiset.sum (Multiset.map_univ m fun y => ({y} : Multiset Λ))
  rwa [Multiset.sum_map_singleton] at e

theorem sum_map {A : Type*} [AddCommMonoid A] (m : Multiset Λ) (f : Λ → A) :
    ∑ y : m.ToType, f y = (m.map f).sum :=
  congrArg Multiset.sum (Multiset.map_univ m f)

/-- A given positive label `x` of the first table changes places with a label of the
second table. The constant depends only on the number of labels. -/
theorem Law.multiple (h : Law T) {n : ℕ} {D E P M P' M' : Multiset Λ} {x : Λ} (hx : x ∈ P)
    (hn : D.card + E.card + P.card + M.card + P'.card + M'.card ≤ n) :
    T (D + P) (E + M) * T (D + P') (E + M') ≤ n * 4 ^ (n - 2) *
      ((M.map fun y => T (D + P.erase x) (E + M.erase y) *
          T (D + x ::ₘ P') (E + y ::ₘ M')).sum +
        (P'.map fun y => T (D + y ::ₘ P.erase x) (E + M) *
          T (D + x ::ₘ P'.erase y) (E + M')).sum) := by
  classical
  have s1 : 0 ≤ (M.map fun y => T (D + P.erase x) (E + M.erase y) *
      T (D + x ::ₘ P') (E + y ::ₘ M')).sum := Multiset.sum_nonneg fun z hz => by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hz
    exact mul_nonneg (h.nonneg _ _) (h.nonneg _ _)
  have s2 : 0 ≤ (P'.map fun y => T (D + y ::ₘ P.erase x) (E + M) *
      T (D + x ::ₘ P'.erase y) (E + M')).sum := Multiset.sum_nonneg fun z hz => by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hz
    exact mul_nonneg (h.nonneg _ _) (h.nonneg _ _)
  by_cases b1 : D.card + P.card = E.card + M.card
  swap
  · rw [h.zero (D + P) (E + M) (by simpa using b1), zero_mul]
    positivity
  by_cases b2 : D.card + P'.card = E.card + M'.card
  swap
  · rw [h.zero (D + P') (E + M') (by simpa using b2), mul_zero]
    positivity
  have e := h.family (D := D) (E := E) (fun y : P.ToType => (y : Λ)) (fun y : M.ToType => (y : Λ))
    (fun y : P'.ToType => (y : Λ)) (fun y : M'.ToType => (y : Λ))
    (by simpa only [Multiset.card_coe] using b1) (by simpa only [Multiset.card_coe] using b2)
    ⟨x, ⟨0, Multiset.count_pos.2 hx⟩⟩
  simp only [total_coe, Multiset.card_coe] at e
  rw [sum_map M fun y => T (D + P.erase x) (E + M.erase y) * T (D + x ::ₘ P') (E + y ::ₘ M'),
    sum_map P' fun y => T (D + y ::ₘ P.erase x) (E + M) * T (D + x ::ₘ P'.erase y) (E + M')] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg s1 s2))
  have k1 : P.card + M'.card ≤ n := by omega
  have k2 : ((P.card + M'.card : ℕ) : ℝ) ≤ n := by exact_mod_cast k1
  gcongr
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
