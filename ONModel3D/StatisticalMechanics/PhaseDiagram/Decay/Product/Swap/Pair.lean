module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Double
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Multiple

/-! Two equal positive labels are taken out together,
large-charge/labelexchange.md (5). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

variable {Λ : Type*} {T : Multiset Λ → Multiset Λ → ℝ}

/-- Two equal labels are taken out together, for labels indexed by finite types. -/
theorem Law.pair_family [DecidableEq Λ] (h : Law T) {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : α → Λ) (m : β → Λ) (x : Λ)
    (hk : 2 + Fintype.card α = Fintype.card β) :
    ∃ j l : β, j ≠ l ∧ T (x ::ₘ x ::ₘ total p) (total m) * T 0 0 ≤
      16 * (2 ^ (Fintype.card β - 3) * Fintype.card β) ^ 4 *
        (T (total p) (((total m).erase (m j)).erase (m l)) * T {x, x} {m j, m l}) := by
  let g : (Bool ⊕ α) ⊕ β → Λ := Sum.elim (Sum.elim (fun _ => x) p) m
  let s : (Bool ⊕ α) ⊕ β → Bool := Sum.elim (fun _ => true) fun _ => false
  let A : Finset ((Bool ⊕ α) ⊕ β) := Finset.univ.disjSum ∅
  let B : Finset ((Bool ⊕ α) ⊕ β) := (∅ : Finset (Bool ⊕ α)).disjSum Finset.univ
  have nn : ∀ S, 0 ≤ select T 0 0 g s S := fun S => h.nonneg _ _
  have c0 : (Finset.univ.filter fun l => s l = false).card = Fintype.card β := by
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp [s]
  have cA : A.card = Fintype.card β := by simp [A]; omega
  have cB : B.card = Fintype.card β := by simp [B]
  have hAB : Disjoint A B := by simp [A, B, Finset.disjoint_left]
  obtain ⟨j', hj, l', hl, jl, e⟩ := (h.quadruple 0 0 g s).double
    (h.select_pos g s (k := Fintype.card β) (by rw [c0])) cA cB hAB
    (i := Sum.inl (Sum.inl true)) (h := Sum.inl (Sum.inl false)) (by simp [A]) (by simp [A])
    (by simp) fun S h1 h2 => by
      congr 1
      simp [select, Fintype.sum_sum_type, g, s, h1, h2]
  obtain ⟨j, rfl⟩ : ∃ j, Sum.inr j = j' := by
    rcases j' with j | j
    · simp [B] at hj
    · exact ⟨j, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l, Sum.inr l = l' := by
    rcases l' with l | l
    · simp [B] at hl
    · exact ⟨l, rfl⟩
  have hjl : j ≠ l := fun q => jl (congrArg _ q)
  have r1 : ∑ y, (if y ≠ j ∧ y ≠ l then ({m y} : Multiset Λ) else 0) =
      ((total m).erase (m j)).erase (m l) := by
    rw [← sum_erase, ← Multiset.erase_cons_head (m l) (∑ y, if y ≠ j ∧ y ≠ l then {m y} else 0),
      ← sum_remove m (fun y => y ≠ j) hjl.symm]
    simp only [ne_eq, ite_not]
  have r2 : ∑ y, (if ¬ y = l → y = j then ({m y} : Multiset Λ) else 0) = {m j, m l} := by
    rw [sum_remove m _ (j := j) (fun _ => rfl),
      sum_remove m _ (j := l) ⟨fun q => absurd rfl q, hjl.symm⟩,
      Finset.sum_eq_zero fun y _ => ite_eq_right (by tauto)]
    rfl
  have e1 : select T 0 0 g s A = T (x ::ₘ x ::ₘ total p) (total m) := by
    simp [select, Fintype.sum_sum_type, g, s, A, sum_single, two_nsmul, Multiset.singleton_add]
  have e2 : select T 0 0 g s B = T 0 0 := by
    simp [select, Fintype.sum_sum_type, g, s, B]
  have e3 : select T 0 0 g s (insert (Sum.inr j) (insert (Sum.inr l)
      ((A.erase (Sum.inl (Sum.inl true))).erase (Sum.inl (Sum.inl false))))) =
      T (total p) (((total m).erase (m j)).erase (m l)) := by
    rw [← r1]
    simp [select, Fintype.sum_sum_type, g, s, A, sum_single]
  have e4 : select T 0 0 g s (insert (Sum.inl (Sum.inl true)) (insert (Sum.inl (Sum.inl false))
      ((B.erase (Sum.inr j)).erase (Sum.inr l)))) = T {x, x} {m j, m l} := by
    rw [← r2]
    simp [select, Fintype.sum_sum_type, g, s, B, two_nsmul, Multiset.singleton_add]
  have q := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) e 2
  simp only [← Real.sqrt_mul (nn _)] at q
  rw [mul_pow _ (√_), Real.sq_sqrt (mul_nonneg (nn _) (nn _)),
    Real.sq_sqrt (mul_nonneg (nn _) (nn _)), e1, e2, e3, e4] at q
  refine ⟨j, l, hjl, q.trans_eq ?_⟩
  ring

/-- Two equal labels are taken out together. The constant depends only on the number of
labels. -/
theorem Law.pair [DecidableEq Λ] (h : Law T) (h0 : T 0 0 = 1) {n : ℕ} {P M : Multiset Λ} {x : Λ}
    (hn : P.card + M.card ≤ n) :
    T (x ::ₘ x ::ₘ P) M ≤ 16 * (2 ^ (n - 3) * n) ^ 4 *
      (M.map fun y => ((M.erase y).map fun w =>
        T {x, x} {y, w} * T P ((M.erase y).erase w)).sum).sum := by
  classical
  have inner : ∀ y, ∀ z ∈ (M.erase y).map (fun w => T {x, x} {y, w} * T P ((M.erase y).erase w)),
      0 ≤ z := fun y z hz => by
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hz
    exact mul_nonneg (h.nonneg _ _) (h.nonneg _ _)
  have outer : ∀ z ∈ M.map (fun y => ((M.erase y).map fun w =>
      T {x, x} {y, w} * T P ((M.erase y).erase w)).sum), 0 ≤ z := fun z hz => by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hz
    exact Multiset.sum_nonneg (inner y)
  by_cases b : 2 + P.card = M.card
  swap
  · rw [h.zero _ _ (by simp only [Multiset.card_cons]; omega)]
    exact mul_nonneg (by positivity) (Multiset.sum_nonneg outer)
  obtain ⟨j, l, hjl, e⟩ := h.pair_family (fun y : P.ToType => (y : Λ)) (fun y : M.ToType => (y : Λ))
    x (by simpa only [Multiset.card_coe] using b)
  simp only [total_coe, Multiset.card_coe, h0, mul_one] at e
  have mem : (l : Λ) ∈ M.erase j := by
    have q : (l : Λ) ∈ (total fun y : M.ToType => (y : Λ)).erase j := by
      rw [← sum_erase, Multiset.mem_sum]
      exact ⟨l, Finset.mem_univ l, by simp [hjl.symm]⟩
    rwa [total_coe] at q
  have le1 := Multiset.single_le_sum outer _ (Multiset.mem_map_of_mem _ (Multiset.coe_mem (x := j)))
  have le2 := Multiset.single_le_sum (inner j) _ (Multiset.mem_map_of_mem _ mem)
  have k1 : (M.card : ℝ) ≤ n := by exact_mod_cast (by omega : M.card ≤ n)
  have k2 : M.card - 3 ≤ n - 3 := by omega
  refine e.trans ?_
  rw [mul_comm (T P _)]
  refine mul_le_mul ?_ (le2.trans le1) (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (by positivity)
  gcongr
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
