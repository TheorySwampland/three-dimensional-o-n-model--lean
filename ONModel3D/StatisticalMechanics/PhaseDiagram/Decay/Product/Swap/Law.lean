module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Set
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Multiset.Fintype

/-! The four-label inequality in all its sign cases, and the set function of a table
of labels, large-charge/labelexchange.md (1). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

variable {Λ : Type*}

/-- The properties of the tables of positive and negative labels. -/
structure Law (T : Multiset Λ → Multiset Λ → ℝ) : Prop where
  symm : ∀ P M, T P M = T M P
  nonneg : ∀ P M, 0 ≤ T P M
  zero : ∀ P M, P.card ≠ M.card → T P M = 0
  pos : ∀ P M, P.card = M.card → 0 < T P M
  cross : ∀ P M a b c d, √(T (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * T P M) ≤
    √(T (a ::ₘ P) (c ::ₘ M) * T (b ::ₘ P) (d ::ₘ M)) +
    √(T (a ::ₘ P) (d ::ₘ M) * T (b ::ₘ P) (c ::ₘ M))
  uncross : ∀ P M a b c d, √(T (a ::ₘ P) (c ::ₘ M) * T (b ::ₘ P) (d ::ₘ M)) ≤
    √(T (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * T P M) +
    √(T (a ::ₘ P) (d ::ₘ M) * T (b ::ₘ P) (c ::ₘ M))
  slide : ∀ P M a b c d, √(T (a ::ₘ b ::ₘ P) (c ::ₘ M) * T (d ::ₘ P) M) ≤
    √(T (a ::ₘ d ::ₘ P) (c ::ₘ M) * T (b ::ₘ P) M) +
    √(T (b ::ₘ d ::ₘ P) (c ::ₘ M) * T (a ::ₘ P) M)
  quad : ∀ P M a b c d, √(T (a ::ₘ b ::ₘ P) M * T (c ::ₘ d ::ₘ P) M) ≤
    √(T (a ::ₘ c ::ₘ P) M * T (b ::ₘ d ::ₘ P) M) +
    √(T (a ::ₘ d ::ₘ P) M * T (b ::ₘ c ::ₘ P) M)

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The table with background `D`, `E`, the positive labels in `S` and the negative ones
outside `S`. -/
def select (T : Multiset Λ → Multiset Λ → ℝ) (D E : Multiset Λ) (g : L → Λ) (s : L → Bool)
    (S : Finset L) : ℝ :=
  T (∑ l, (if s l = true ∧ l ∈ S then {g l} else 0) + D)
    (∑ l, (if s l = false ∧ l ∉ S then {g l} else 0) + E)

theorem sum_split {A : Type*} [AddCommMonoid A] (f : L → A) {a b c d : L} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ l, f l = f a + (f b + (f c + (f d + ∑ l ∈ Finset.univ \ {a, b, c, d}, f l))) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ {a, b, c, d}), add_comm,
    Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  simp only [add_assoc]

/-- The set function of a table satisfies the four-element inequality. -/
theorem Law.quadruple {T : Multiset Λ → Multiset Λ → ℝ} (h : Law T) (D E : Multiset Λ)
    (g : L → Λ) (s : L → Bool) : Quadruple fun S => √(select T D E g s S) := by
  intro R a b c d ha hb hc hd hab hac had hbc hbd hcd
  simp only [← Real.sqrt_mul (h.nonneg _ _), select]
  simp only [sum_split _ hab hac had hbc hbd hcd]
  have e1 : ∀ x ∈ ({a, b, c, d} : Finset L), ∀ y ∈ ({a, b, c, d} : Finset L),
      ∑ l ∈ Finset.univ \ {a, b, c, d},
        (if s l = true ∧ l ∈ insert x (insert y R) then ({g l} : Multiset Λ) else 0) =
      ∑ l ∈ Finset.univ \ {a, b, c, d}, if s l = true ∧ l ∈ R then {g l} else 0 := by
    intro x hx y hy
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := (Finset.mem_sdiff.1 hl).2
    have hx' : l ≠ x := fun e => hl' (e ▸ hx)
    have hy' : l ≠ y := fun e => hl' (e ▸ hy)
    simp only [Finset.mem_insert, hx', hy', false_or]
  have e2 : ∀ x ∈ ({a, b, c, d} : Finset L), ∀ y ∈ ({a, b, c, d} : Finset L),
      ∑ l ∈ Finset.univ \ {a, b, c, d},
        (if s l = false ∧ l ∉ insert x (insert y R) then ({g l} : Multiset Λ) else 0) =
      ∑ l ∈ Finset.univ \ {a, b, c, d}, if s l = false ∧ l ∉ R then {g l} else 0 := by
    intro x hx y hy
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := (Finset.mem_sdiff.1 hl).2
    have hx' : l ≠ x := fun e => hl' (e ▸ hx)
    have hy' : l ≠ y := fun e => hl' (e ▸ hy)
    simp only [Finset.mem_insert, hx', hy', false_or]
  have ma : a ∈ ({a, b, c, d} : Finset L) := by simp
  have mb : b ∈ ({a, b, c, d} : Finset L) := by simp
  have mc : c ∈ ({a, b, c, d} : Finset L) := by simp
  have md : d ∈ ({a, b, c, d} : Finset L) := by simp
  rw [e1 a ma b mb, e1 c mc d md, e1 a ma c mc, e1 b mb d md, e1 a ma d md, e1 b mb c mc,
    e2 a ma b mb, e2 c mc d md, e2 a ma c mc, e2 b mb d md, e2 a ma d md, e2 b mb c mc]
  generalize ∑ l ∈ Finset.univ \ {a, b, c, d},
    (if s l = true ∧ l ∈ R then ({g l} : Multiset Λ) else 0) = P₀
  generalize ∑ l ∈ Finset.univ \ {a, b, c, d},
    (if s l = false ∧ l ∉ R then ({g l} : Multiset Λ) else 0) = M₀
  clear e1 e2 ma mb mc md
  cases sa : s a <;> cases sb : s b <;> cases sc : s c <;> cases sd : s d <;>
    simp only [Finset.mem_insert, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hab.symm,
      hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, reduceCtorEq, or_self, or_false,
      or_true, and_true, and_false, not_true_eq_false, not_false_eq_true, ite_true,
      ite_false, zero_add, Multiset.singleton_add, Multiset.cons_add] <;>
    generalize P₀ + D = P <;> generalize M₀ + E = M
  · simpa only [h.symm, mul_comm, add_comm, Multiset.cons_swap] using
      h.quad M P (g a) (g b) (g c) (g d)
  · simpa only [h.symm, mul_comm, add_comm, Multiset.cons_swap] using
      h.slide M P (g a) (g b) (g d) (g c)
  · simpa only [h.symm, mul_comm, add_comm, Multiset.cons_swap] using
      h.slide M P (g a) (g b) (g c) (g d)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.cross P M (g c) (g d) (g a) (g b)
  · simpa only [h.symm, mul_comm, add_comm, Multiset.cons_swap] using
      h.slide M P (g c) (g d) (g b) (g a)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.uncross P M (g b) (g d) (g c) (g a)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.uncross P M (g b) (g c) (g d) (g a)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.slide P M (g c) (g d) (g a) (g b)
  · simpa only [h.symm, mul_comm, add_comm, Multiset.cons_swap] using
      h.slide M P (g c) (g d) (g a) (g b)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.uncross P M (g a) (g d) (g c) (g b)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.uncross P M (g a) (g c) (g d) (g b)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.slide P M (g c) (g d) (g b) (g a)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.cross P M (g a) (g b) (g c) (g d)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.slide P M (g a) (g b) (g c) (g d)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.slide P M (g a) (g b) (g d) (g c)
  · simpa only [mul_comm, add_comm, Multiset.cons_swap] using
      h.quad P M (g a) (g b) (g c) (g d)

/-- The table of a selection is balanced exactly for one number of selected labels. -/
theorem Law.select_pos {T : Multiset Λ → Multiset Λ → ℝ} (h : Law T) {D E : Multiset Λ}
    (g : L → Λ) (s : L → Bool) {k : ℕ}
    (hk : D.card + k = E.card + (Finset.univ.filter fun l => s l = false).card)
    (S : Finset L) (hS : S.card = k) : 0 < √(select T D E g s S) := by
  refine Real.sqrt_pos.2 (h.pos _ _ ?_)
  have c1 : (∑ l, (if s l = true ∧ l ∈ S then ({g l} : Multiset Λ) else 0)).card =
      (S.filter fun l => s l = true).card := by
    rw [← Finset.sum_filter, Multiset.card_sum]
    simp only [Multiset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext l; simp [and_comm]
  have c2 : (∑ l, (if s l = false ∧ l ∉ S then ({g l} : Multiset Λ) else 0)).card =
      ((Finset.univ.filter fun l => s l = false) \ S).card := by
    rw [← Finset.sum_filter, Multiset.card_sum]
    simp only [Multiset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext l; simp
  have c3 := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun l => s l = false) S
  have c4 := Finset.card_filter_add_card_filter_not (s := S) fun l => s l = true
  have c5 : (Finset.univ.filter fun l => s l = false) ∩ S = S.filter fun l => ¬ s l = true := by
    ext l; simp [and_comm]
  rw [c5] at c3
  rw [Multiset.card_add, Multiset.card_add, c1, c2]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
