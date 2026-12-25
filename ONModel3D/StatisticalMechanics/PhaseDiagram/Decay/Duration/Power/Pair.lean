module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Single

/-! The second table of one exchange in reconnect/power.md: complete dipoles with one
or two double labels, each of them with its auxiliary label. The second table
of these exchanges is a single dipole or a pair of dipoles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]
  {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η : ℝ} {m : ℕ}

/-- Complete dipoles have no small mass, reconnect/power.md (4). -/
theorem Dipolar.dipoles (h : Dipolar F s a B K η m) (S : Finset C) (hS : S.card ≤ m) :
    1 / 4 * ∏ c ∈ S, a c ^ 2 ≤ F (dip O S) (dip O S) := by
  have hη := h.link_nonneg
  have ha (S : Finset C) : 0 < ∏ c ∈ S, a c := Finset.prod_pos fun c _ => h.pos c
  let u (S : Finset C) := √(F (dip O S) (dip O S)) / ∏ c ∈ S, a c
  have hu : 1 / 2 ≤ u S := by
    refine lower (δ := 2 * (m * η)) (m := m) (by positivity) ?_ ?_ ?_ ?_ ?_ S hS
    · rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp
      · linarith [h.small, show 0 ≤ (m : ℝ) ^ 3 * η by positivity]
    · simp [u, dip, h.empty]
    · intro c
      have hd : F (dip O {c}) (dip O {c}) = a c ^ 2 := by simpa [dip] using h.dipole c
      simp only [u, hd, Finset.prod_singleton]
      rw [Real.sqrt_sq (h.pos c).le, div_self (h.pos c).ne']
    · exact fun S => div_nonneg (Real.sqrt_nonneg _) (ha S).le
    · intro S c d hc hd hcd hm
      have hx := h.exchange (dip O S) (dip O S) 0 {.inl c} {.inl d} {.inl d} (.inl c)
      simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.erase_singleton] at hx
      have hcd' : c ∉ insert d S := by simp [hcd, hc]
      have e0 (c : C) (hc : c ∉ S) : dip O S + {.inl c} = dip O (insert c S) := by
        rw [dip_insert hc, ← Multiset.singleton_add, add_comm]
      have e1 (c : C) (hc : c ∉ S) : dip O S + .inl c ::ₘ 0 = dip O (insert c S) := e0 c hc
      have e2 : dip O S + .inl c ::ₘ {.inl d} = dip O (insert c (insert d S)) := by
        rw [dip_insert hcd', dip_insert hd, Multiset.add_cons, add_comm, Multiset.singleton_add]
      rw [e1 c hc, e1 d hd, e0 c hc, e0 d hd, e2, add_zero] at hx
      have hcross (c d : C) (hc : c ∉ S) (hd : d ∉ S) (hcd : c ≠ d) :
          F (dip O (insert c S)) (dip O (insert d S)) ≤
            2 * (m * η) * ((∏ c ∈ insert c S, a c) * ∏ c ∈ insert d S, a c) := by
        have hr := h.row (dip O (insert c S)) (dip O (insert d S))
        rw [prod_dip, prod_dip, dip_insert hd, Multiset.map_cons, Multiset.prod_cons] at hr
        have hrow : ((dip O (insert c S)).map fun x => link η x (.inl d)).sum ≤ m * η := by
          have hs : ((dip O (insert c S)).map fun x => link η x (.inl d)).sum =
              ∑ e ∈ insert c S, link η (.inl e : C ⊕ O) (.inl d) := by
            simp only [dip, Multiset.map_map, Function.comp_def]
            rfl
          have he : ∀ e ∈ insert c S, link η (.inl e : C ⊕ O) (.inl d) = η := by
            intro e he
            refine ite_eq_right fun h => ?_
            subst h
            exact (Finset.mem_insert.mp he).elim hcd.symm hd
          rw [hs, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
            Finset.card_insert_of_notMem hc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hη
        have hq := (prod_le (link_pos_sum hη (dip O (insert c S)))
          (sum_link_dip hη (insert c S)) (dip O S)).trans (h.cost
            (by rw [Finset.card_insert_of_notMem hc]; exact hm) (by rw [card_dip]; omega))
        have hp := mul_le_mul hrow hq (Multiset.prod_nonneg fun t ht => by
          obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ht
          exact link_pos_sum hη _ z) (by positivity)
        rw [← dip_insert hd] at hr
        exact hr.trans ((mul_le_mul_of_nonneg_left hp
          (mul_nonneg (ha _).le (ha _).le)).trans_eq (by ring))
      have h2 : √(F (dip O (insert d S)) (dip O (insert c S)) *
          F (dip O (insert c S)) (dip O (insert d S))) ≤
          2 * (m * η) * ((∏ c ∈ insert c S, a c) * ∏ c ∈ insert d S, a c) := by
        refine (Real.sqrt_le_sqrt (mul_le_mul (hcross d c hd hc hcd.symm)
          (hcross c d hc hd hcd) (h.nonneg _ _) ?_)).trans_eq ?_
        · have := (ha (insert c S)).le
          have := (ha (insert d S)).le
          positivity
        · rw [mul_comm (∏ c ∈ insert d S, a c), Real.sqrt_mul_self]
          have := (ha (insert c S)).le
          have := (ha (insert d S)).le
          positivity
      have h3 := hx.trans (add_le_add_right h2 _)
      rw [Real.sqrt_mul (h.nonneg _ _), Real.sqrt_mul (h.nonneg _ _)] at h3
      have e3 : (∏ c ∈ S, a c) * ∏ c ∈ insert c (insert d S), a c =
          (∏ c ∈ insert c S, a c) * ∏ c ∈ insert d S, a c := by
        rw [Finset.prod_insert hcd', Finset.prod_insert hd, Finset.prod_insert hc]
        ring
      simp only [u]
      rw [div_mul_div_comm, div_mul_div_comm, e3, div_add' _ _ _
        (mul_pos (ha _) (ha _)).ne']
      exact div_le_div_of_nonneg_right h3 (mul_pos (ha _) (ha _)).le
  have h1 := (le_div_iff₀ (ha S)).mp hu
  have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (ha S).le) h1 2
  rw [Real.sq_sqrt (h.nonneg _ _), mul_pow] at h2
  rw [Finset.prod_pow]
  linarith

/-- One double label with its auxiliary label. -/
theorem Dipolar.single (h : Dipolar F s a B K η m) {c : C} (hs : s c = true) {T : Finset C}
    (hc : c ∉ T) (M : Multiset (C ⊕ O)) (hT : T.card + 1 ≤ m) (hM : M.card + 1 ≤ m) :
    F (.inl c ::ₘ .inl c ::ₘ dip O T) (.inl c ::ₘ M) ≤
      2 * (m : ℝ) ^ 2 * K * (B c * a c * ((∏ d ∈ T, a d) * (M.map (weight a)).prod)) := by
  have hK := zero_le_one.trans h.one_le
  have hB := h.double_nonneg c
  have hac := h.pos c
  have hp : 0 < ∏ d ∈ T, a d := Finset.prod_pos fun c _ => h.pos c
  have hw := h.prod_pos M
  have hx := h.swap {.inl c} {.inl c} (dip O T) M 0 0 (.inl c)
    (V := 2 * K * (B c * a c ^ 3 * ((∏ d ∈ T, a d) * (M.map (weight a)).prod)))
    (by positivity) (by simp; omega) (by
      intro y hy
      have hw' := h.prod_pos (M.erase y)
      have hy' := h.weight_pos y
      have h1 := h.distinct (insert c T) (.inl c ::ₘ M.erase y)
        (by rw [Finset.card_insert_of_notMem hc]; exact hT)
        (by rw [Multiset.card_cons]; exact (Nat.succ_le_succ (Multiset.card_le_card
          (Multiset.erase_le y M))).trans hM)
      have h2 := h.triple c (.inl c) y hs
      rw [dip_insert hc, Finset.prod_insert hc, Multiset.map_cons, Multiset.prod_cons] at h1
      have h3 := mul_le_mul h1 h2 (h.nonneg _ _) (by simp only [weight]; positivity)
      simp only [Multiset.singleton_add]
      refine h3.trans_eq ?_
      rw [← Multiset.prod_map_erase hy]
      simp only [weight]
      ring) (by simp)
  simp only [Multiset.singleton_add, add_zero] at hx
  rw [h.dipole] at hx
  refine le_of_mul_le_mul_right (hx.trans_eq ?_) (pow_pos hac 2)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
