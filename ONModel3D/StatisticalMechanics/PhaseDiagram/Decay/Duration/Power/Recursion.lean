module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Twin

/-! The recursion of reconnect/power.md, 总递推和求和. Every exchange resolves at least
one double label and costs a fixed power of the number of labels, so the total
cost for `n` double labels is `(C m) ^ (C n)` and that of the final row bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]
  {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η : ℝ} {m : ℕ}

/-- Two labels at every centre of `U`. -/
def dbl (O : Type) (U : Finset C) : Multiset (C ⊕ O) := dip O U + dip O U

omit [DecidableEq O] in
theorem dbl_insert {c : C} {U : Finset C} (h : c ∉ U) :
    dbl O (insert c U) = .inl c ::ₘ .inl c ::ₘ dbl O U := by
  simp only [dbl, dip_insert h, Multiset.cons_add, Multiset.add_cons]

/-- The claim for `n` double labels, with the cost `L` of one step. -/
def Level (F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ) (s : C → Bool)
    (a B : C → ℝ) (m : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∀ (U V : Finset C) (X Y : Multiset (C ⊕ O)), (∀ c ∈ U, s c = true) → (∀ c ∈ V, s c = false) →
    2 * U.card + X.card + 4 ≤ m → 2 * V.card + Y.card + 4 ≤ m → U.card + V.card = n →
    F (dbl O U + X) (dbl O V + Y) ≤ L ^ n * (m : ℝ) ^ m *
      ((∏ c ∈ U, B c) * (∏ c ∈ V, B c) * ((X.map (weight a)).prod * (Y.map (weight a)).prod))

omit [DecidableEq C] [DecidableEq O] in
theorem Level.flip {L : ℝ} {n : ℕ} (h : Level (fun P M => F M P) (fun c => !s c) a B m L n) :
    Level F s a B m L n := by
  intro U V X Y hU hV hX hY hn
  refine (h V U Y X (fun c hc => by simp [hV c hc]) (fun c hc => by simp [hU c hc]) hY hX
    (by omega)).trans_eq ?_
  ring

omit [DecidableEq O] in
private theorem link_le_one (hη : η ≤ 1) (x y : C ⊕ O) : link η x y ≤ 1 := by
  rcases x with c | o <;> rcases y with d | p <;> simp only [link]
  · split_ifs
    · exact le_rfl
    · exact hη
  · exact hη
  · exact hη
  · exact le_rfl

theorem Dipolar.base (h : Dipolar F s a B K η m) (hm : 1 ≤ m) (L : ℝ) :
    Level F s a B m L 0 := by
  intro U V X Y _ _ hX hY hn
  obtain rfl : U = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain rfl : V = ∅ := Finset.card_eq_zero.mp (by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hη : η ≤ 1 := by
    have h1 := h.small
    have h2 : (1 : ℝ) ≤ m ^ 3 := one_le_pow₀ hm'
    nlinarith [h.link_nonneg]
  have hr (y : C ⊕ O) : (X.map fun x => link η x y).sum ≤ m := by
    have := Multiset.sum_le_card_nsmul (X.map fun x => link η x y) 1 (by
      intro t ht
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ht
      exact link_le_one hη x y)
    rw [Multiset.card_map, nsmul_eq_mul, mul_one] at this
    exact this.trans (by exact_mod_cast (show X.card ≤ m by omega))
  have hq := (prod_le (link_pos_sum h.link_nonneg X) hr Y).trans
    (pow_le_pow_right₀ hm' (show Y.card ≤ m by omega))
  simp only [dbl, dip, Finset.empty_val, Multiset.map_zero, zero_add, pow_zero, one_mul,
    Finset.prod_empty]
  exact (h.row X Y).trans ((mul_le_mul_of_nonneg_left hq
    (mul_nonneg (h.prod_pos X).le (h.prod_pos Y).le)).trans_eq (mul_comm _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
