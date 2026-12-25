module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Lower
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Tables with at most one label of each sign at every long centre, the dipoles
of reconnect/power.md (4), (5), and one double label with its auxiliary label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]
  {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η V : ℝ} {m : ℕ}

/-- One label at every centre of `S`. -/
def dip (O : Type) (S : Finset C) : Multiset (C ⊕ O) := S.val.map .inl

omit [DecidableEq C] [DecidableEq O] in
@[simp] theorem card_dip (S : Finset C) : (dip O S).card = S.card := by simp [dip]

omit [DecidableEq O] in
theorem dip_insert {c : C} {S : Finset C} (h : c ∉ S) :
    dip O (insert c S) = .inl c ::ₘ dip O S := by
  simp [dip, Finset.insert_val_of_notMem h]

omit [DecidableEq C] [DecidableEq O] in
theorem prod_dip (a : C → ℝ) (S : Finset C) :
    ((dip O S).map (weight a)).prod = ∏ c ∈ S, a c := by
  simp only [dip, Multiset.map_map, Function.comp_def, weight]
  rfl

omit [DecidableEq O] in
theorem dip_erase {c : C} {S : Finset C} (h : c ∈ S) :
    .inl c ::ₘ dip O (S.erase c) = dip O S := by
  rw [← dip_insert (Finset.notMem_erase c S), Finset.insert_erase h]

/-- An exchange in which all outputs are at most `V`. -/
theorem Dipolar.swap (h : Dipolar F s a B K η m) (G E P M P' M' : Multiset (C ⊕ O))
    (x : C ⊕ O) (hV : 0 ≤ V) (hc : M.card + P'.card ≤ m)
    (h1 : ∀ y ∈ M, F (G + P) (E + M.erase y) * F (G + x ::ₘ P') (E + y ::ₘ M') ≤ V)
    (h2 : ∀ y ∈ P', F (G + y ::ₘ P) (E + M) * F (G + x ::ₘ P'.erase y) (E + M') ≤ V) :
    F (G + x ::ₘ P) (E + M) * F (G + P') (E + M') ≤ (m : ℝ) ^ 2 * V := by
  have hx := h.exchange G E P M P' M' x
  have h3 := Multiset.sum_le_card_nsmul (M.map fun y =>
      √(F (G + P) (E + M.erase y) * F (G + x ::ₘ P') (E + y ::ₘ M'))) √V (by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ht
    exact Real.sqrt_le_sqrt (h1 y hy))
  have h4 := Multiset.sum_le_card_nsmul (P'.map fun y =>
      √(F (G + y ::ₘ P) (E + M) * F (G + x ::ₘ P'.erase y) (E + M'))) √V (by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ht
    exact Real.sqrt_le_sqrt (h2 y hy))
  rw [Multiset.card_map, nsmul_eq_mul] at h3 h4
  have hm : ((M.card + P'.card : ℕ) : ℝ) ≤ m := by exact_mod_cast hc
  have hs : √(F (G + x ::ₘ P) (E + M) * F (G + P') (E + M')) ≤ m * √V := by
    refine hx.trans ((add_le_add h3 h4).trans ?_)
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg V)
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)), mul_pow, Real.sq_sqrt hV] at this

/-- The row of one label against distinct centres. -/
theorem sum_link_dip (hη : 0 ≤ η) (S : Finset C) (y : C ⊕ O) :
    ((dip O S).map fun x => link η x y).sum ≤ 1 + S.card * η := by
  have hs : ((dip O S).map fun x => link η x y).sum = ∑ c ∈ S, link η (.inl c : C ⊕ O) y := by
    simp only [dip, Multiset.map_map, Function.comp_def]
    rfl
  rw [hs]
  have hb (c : C) : link η (.inl c : C ⊕ O) y ≤ (if y = .inl c then 1 else 0) + η := by
    cases y with
    | inl d =>
      by_cases hc : c = d
      · subst hc
        simp [link, hη]
      · simp [link, hc, Ne.symm hc]
    | inr o => simp [link]
  refine (Finset.sum_le_sum fun c _ => hb c).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add_left ?_ _
  cases y with
  | inl d =>
    simp only [Sum.inl.injEq, Finset.sum_ite_eq]
    split_ifs <;> norm_num
  | inr o => simp

theorem Dipolar.cost (h : Dipolar F s a B K η m) {n k : ℕ} (hn : n ≤ m) (hk : k ≤ m) :
    (1 + n * η) ^ k ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · obtain rfl : k = 0 := by omega
    norm_num
  have hη := h.link_nonneg
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hx : (k : ℝ) * (n * η) ≤ 1 / 64 := by
    have h2 : (k : ℝ) * (n * η) ≤ m * (m * η) := by gcongr
    have h3 : (m : ℝ) * (m * η) ≤ m ^ 3 * η := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m : ℝ) ^ 2 * η by positivity)
      nlinarith
    linarith [h.small]
  calc (1 + n * η) ^ k ≤ Real.exp (n * η) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp ((n : ℝ) * η)]
    _ = Real.exp (k * (n * η)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (1 / 64) := Real.exp_le_exp.mpr hx
    _ ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 64) (by norm_num) (by norm_num)
        norm_num at this ⊢
        linarith

omit [DecidableEq C] [DecidableEq O] in
theorem prod_le {f : C ⊕ O → ℝ} {t : ℝ} (hf : ∀ y, 0 ≤ f y) (ht : ∀ y, f y ≤ t)
    (M : Multiset (C ⊕ O)) : (M.map f).prod ≤ t ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul (ht y) ih (Multiset.prod_nonneg fun a ha => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hf z) ((hf y).trans (ht y))

omit [DecidableEq O] in
theorem link_pos_sum (hη : 0 ≤ η) (P : Multiset (C ⊕ O)) (y : C ⊕ O) :
    0 ≤ (P.map fun x => link η x y).sum := by
  refine Multiset.sum_nonneg fun t ht => ?_
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ht
  rcases x with c | o <;> rcases y with d | p <;> simp only [link]
  · split_ifs
    · exact zero_le_one
    · exact hη
  · exact hη
  · exact hη
  · exact zero_le_one

/-- Distinct long centres on one side. -/
theorem Dipolar.distinct (h : Dipolar F s a B K η m) (S : Finset C) (M : Multiset (C ⊕ O))
    (hS : S.card ≤ m) (hM : M.card ≤ m) :
    F (dip O S) M ≤ 2 * ((∏ c ∈ S, a c) * (M.map (weight a)).prod) := by
  have hr := h.row (dip O S) M
  rw [prod_dip] at hr
  have hp : 0 ≤ (∏ c ∈ S, a c) * (M.map (weight a)).prod :=
    mul_nonneg (Finset.prod_nonneg fun c _ => (h.pos c).le) (h.prod_pos M).le
  have hb := (prod_le (link_pos_sum h.link_nonneg (dip O S)) (sum_link_dip h.link_nonneg S) M).trans
    (h.cost hS hM)
  refine hr.trans ((mul_le_mul_of_nonneg_left hb hp).trans_eq (mul_comm _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
