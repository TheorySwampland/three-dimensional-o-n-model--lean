module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Recursion

/-! One step of the recursion of reconnect/power.md and the final bound. The second table
has the dipole of the chosen double label and one dipole at every opposite one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]
  {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η : ℝ} {m n : ℕ}

/-- The cost of one step. -/
def toll (m : ℕ) (K : ℝ) : ℝ := 64 * (m : ℝ) ^ 8 * K ^ 2

theorem Dipolar.step (h : Dipolar F s a B K η m)
    (ih : ∀ k ≤ n, Level F s a B m (toll m K) k) {c : C} {U V : Finset C} (hcU : c ∉ U)
    {X Y : Multiset (C ⊕ O)} (hc : s c = true) (hU : ∀ c ∈ U, s c = true)
    (hV : ∀ c ∈ V, s c = false) (hX : 2 * U.card + 2 + X.card + 4 ≤ m)
    (hY : 2 * V.card + Y.card + 4 ≤ m) (hn : U.card + V.card = n) :
    F (dbl O (insert c U) + X) (dbl O V + Y) ≤ toll m K ^ (n + 1) * (m : ℝ) ^ m *
      ((∏ c ∈ insert c U, B c) * (∏ c ∈ V, B c) *
        ((X.map (weight a)).prod * (Y.map (weight a)).prod)) := by
  have hK := h.one_le
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hcV : c ∉ V := fun h => absurd (hV c h) (by simp [hc])
  have hac := h.pos c
  have hBc := h.double_nonneg c
  have hBU : 0 ≤ ∏ c ∈ U, B c := Finset.prod_nonneg fun c _ => h.double_nonneg c
  have hBV : 0 ≤ ∏ c ∈ V, B c := Finset.prod_nonneg fun c _ => h.double_nonneg c
  have haV : 0 < ∏ c ∈ V, a c := Finset.prod_pos fun c _ => h.pos c
  have hwX := h.prod_pos X
  have hwY := h.prod_pos Y
  have hL : 1 ≤ toll m K := by
    have h1 : (1 : ℝ) ≤ m ^ 8 := one_le_pow₀ hm
    have h2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    unfold toll
    nlinarith
  let Z := toll m K ^ n * (m : ℝ) ^ m
  have hZ : 0 ≤ Z := by positivity
  let T := 16 * (m : ℝ) ^ 6 * K ^ 2
  have hT : 2 * (m : ℝ) ^ 2 * K ≤ T := by
    have h1 : (m : ℝ) ^ 2 ≤ m ^ 6 := pow_le_pow_right₀ hm (by norm_num)
    have h2 : K ≤ K ^ 2 := by nlinarith
    have := mul_le_mul h1 h2 (by linarith) (by positivity)
    unfold T
    nlinarith [show 0 ≤ (m : ℝ) ^ 6 * K ^ 2 by positivity]
  have hpre (U V : Finset C) (X Y : Multiset (C ⊕ O)) (hU : ∀ c ∈ U, s c = true)
      (hV : ∀ c ∈ V, s c = false) (hX : 2 * U.card + X.card + 4 ≤ m)
      (hY : 2 * V.card + Y.card + 4 ≤ m) (hn : U.card + V.card ≤ n) :
      F (dbl O U + X) (dbl O V + Y) ≤ Z *
      ((∏ c ∈ U, B c) * (∏ c ∈ V, B c) * ((X.map (weight a)).prod * (Y.map (weight a)).prod)) := by
    refine (ih _ hn U V X Y hU hV hX hY rfl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hn) (by positivity)) ?_)
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun c _ => h.double_nonneg c)
      (Finset.prod_nonneg fun c _ => h.double_nonneg c)) (mul_pos (h.prod_pos X) (h.prod_pos Y)).le
  let W := B c * (∏ c ∈ U, B c) * (∏ c ∈ V, B c) *
    ((X.map (weight a)).prod * (Y.map (weight a)).prod)
  have hW : 0 ≤ W := by unfold W; positivity
  have he {d : C} (hd : d ∈ V) : (dip O V).erase (.inl d) = dip O (V.erase d) := by
    rw [← dip_erase hd, Multiset.erase_cons_head]
  have hx := h.swap {.inl c} (dip O V) (dbl O U + X) (dip O V + Y) (dip O V) {.inl c} (.inl c)
    (V := T * Z * W * (a c * ∏ c ∈ V, a c) ^ 2) (by positivity)
    (by simp only [Multiset.card_add, card_dip]; omega) (by
      intro y hy
      by_cases hyV : y ∈ dip O V
      · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hyV
        have hd : d ∈ V := hd
        rw [Multiset.erase_add_left_pos _ hyV, he hd]
        have hcard := Finset.card_erase_add_one hd
        have h1 := hpre U (V.erase d) (.inl c ::ₘ X) (.inl d ::ₘ Y) hU
          (fun e he => hV e (Finset.mem_of_mem_erase he)) (by rw [Multiset.card_cons]; omega)
          (by rw [Multiset.card_cons]; omega) (by omega)
        have h2 := h.twin hc (hV d hd) (S := V.erase d)
          (fun h => hcV (Finset.mem_of_mem_erase h)) (Finset.notMem_erase d V) (by omega)
        rw [dip_erase hd] at h2
        have e1 : ({.inl c} + (dbl O U + X) : Multiset (C ⊕ O)) = dbl O U + .inl c ::ₘ X := by
          simp only [← Multiset.singleton_add]; abel
        have e2 : dip O V + (dip O (V.erase d) + Y) = dbl O (V.erase d) + .inl d ::ₘ Y := by
          rw [← dip_erase hd]
          simp only [← Multiset.singleton_add, dbl]; abel
        have e3 : dip O V + .inl d ::ₘ {.inl c} =
            .inl c ::ₘ .inl d ::ₘ dip O V := by
          simp only [← Multiset.singleton_add]; abel
        rw [e1, e2, e3, Multiset.singleton_add]
        have had := h.pos d
        have hBd := h.double_nonneg d
        refine (mul_le_mul h1 h2 (h.nonneg _ _) (mul_nonneg hZ (mul_nonneg (mul_nonneg hBU
          (Finset.prod_nonneg fun c _ => h.double_nonneg c))
          (mul_pos (h.prod_pos _) (h.prod_pos _)).le))).trans_eq ?_
        unfold W T
        rw [← Finset.mul_prod_erase V B hd, ← Finset.mul_prod_erase V a hd, Finset.prod_pow]
        simp only [Multiset.map_cons, Multiset.prod_cons, weight]
        ring
      · have hyY := (Multiset.mem_add.mp hy).resolve_left hyV
        rw [Multiset.erase_add_right_pos _ hyY]
        have hcard := Multiset.card_erase_add_one hyY
        have h1 := hpre U V (.inl c ::ₘ X) (Y.erase y) hU hV (by rw [Multiset.card_cons]; omega)
          (by omega) hn.le
        have h2 := h.single hc hcV (y ::ₘ dip O V) (by omega)
          (by rw [Multiset.card_cons, card_dip]; omega)
        have e1 : ({.inl c} + (dbl O U + X) : Multiset (C ⊕ O)) = dbl O U + .inl c ::ₘ X := by
          simp only [← Multiset.singleton_add]; abel
        have e2 : dip O V + (dip O V + Y.erase y) = dbl O V + Y.erase y := (add_assoc _ _ _).symm
        have e3 : dip O V + y ::ₘ {.inl c} = .inl c ::ₘ y ::ₘ dip O V := by
          simp only [← Multiset.singleton_add]; abel
        rw [e1, e2, e3, Multiset.singleton_add]
        have hwy := h.weight_pos y
        have hwe := h.prod_pos (Y.erase y)
        have h3 := h2.trans (mul_le_mul_of_nonneg_right hT (mul_nonneg (mul_nonneg hBc hac.le)
          (mul_pos haV (h.prod_pos _)).le))
        refine (mul_le_mul h1 h3 (h.nonneg _ _) (mul_nonneg hZ (mul_nonneg (mul_nonneg hBU hBV)
          (mul_pos (h.prod_pos _) hwe).le))).trans_eq ?_
        unfold W
        rw [← Multiset.prod_map_erase hyY]
        simp only [Multiset.map_cons, Multiset.prod_cons, weight, prod_dip]
        ring) (by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hy
      have hd : d ∈ V := hd
      rw [he hd]
      have hcard := Finset.card_erase_add_one hd
      have h1 := hpre U V (.inl c ::ₘ .inl d ::ₘ X) Y hU hV
        (by simp only [Multiset.card_cons]; omega) hY hn.le
      have h2 := h.single hc (T := V.erase d) (fun h => hcV (Finset.mem_of_mem_erase h)) (dip O V)
        (by omega) (by rw [card_dip]; omega)
      have e1 : ({.inl c} + .inl d ::ₘ (dbl O U + X) : Multiset (C ⊕ O)) =
          dbl O U + .inl c ::ₘ .inl d ::ₘ X := by
        simp only [← Multiset.singleton_add]; abel
      have e2 : dip O V + (dip O V + Y) = dbl O V + Y := (add_assoc _ _ _).symm
      have e3 : dip O V + {.inl c} = .inl c ::ₘ dip O V := by
        simp only [← Multiset.singleton_add]; abel
      rw [e1, e2, e3, Multiset.singleton_add]
      have had := h.pos d
      have haE : 0 < ∏ e ∈ V.erase d, a e := Finset.prod_pos fun c _ => h.pos c
      have h3 := h2.trans (mul_le_mul_of_nonneg_right hT (mul_nonneg (mul_nonneg hBc hac.le)
        (mul_pos haE (h.prod_pos _)).le))
      refine (mul_le_mul h1 h3 (h.nonneg _ _) (mul_nonneg hZ (mul_nonneg (mul_nonneg hBU hBV)
        (mul_pos (h.prod_pos _) hwY).le))).trans_eq ?_
      unfold W
      rw [← Finset.mul_prod_erase V a hd]
      simp only [Multiset.map_cons, Multiset.prod_cons, weight, prod_dip]
      rw [← Finset.mul_prod_erase V a hd]
      ring)
  have hq := h.dipoles (insert c V) (by rw [Finset.card_insert_of_notMem hcV]; omega)
  have e1 : ({.inl c} + .inl c ::ₘ (dbl O U + X) : Multiset (C ⊕ O)) =
      dbl O (insert c U) + X := by
    rw [dbl_insert hcU]
    simp only [← Multiset.singleton_add]; abel
  have e2 : dip O V + (dip O V + Y) = dbl O V + Y := (add_assoc _ _ _).symm
  have e3 : dip O V + {.inl c} = dip O (insert c V) := by
    rw [dip_insert hcV]
    simp only [← Multiset.singleton_add]; abel
  rw [e1, e2, e3, Multiset.singleton_add, ← dip_insert hcV] at hx
  rw [Finset.prod_pow, Finset.prod_insert hcV] at hq
  have hy := (mul_le_mul_of_nonneg_left hq (h.nonneg _ _)).trans hx
  refine le_of_mul_le_mul_right (hy.trans_eq ?_)
    (show 0 < 1 / 4 * (a c * ∏ c ∈ V, a c) ^ 2 by positivity)
  rw [Finset.prod_insert hcU]
  unfold Z W T
  have ht : toll m K ^ (n + 1) = toll m K ^ n * (64 * (m : ℝ) ^ 8 * K ^ 2) := pow_succ _ _
  rw [ht]
  ring

/-- The bound of reconnect/power.md (6) before the scales are inserted. -/
theorem Dipolar.level (h : Dipolar F s a B K η m) (n : ℕ) (hm : 1 ≤ m) :
    Level F s a B m (toll m K) n := by
  induction n using Nat.strong_induction_on generalizing F s with
  | _ n ih =>
    rcases n with _ | n
    · exact h.base hm _
    intro U V X Y hU hV hX hY hn
    rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · rw [Finset.card_empty, zero_add] at hn
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
      have hcard := Finset.card_erase_add_one hc
      have hs := h.flip.step (n := n) (fun k hk => ih k (by omega) h.flip) (Finset.notMem_erase c V)
        (U := V.erase c) (V := ∅) (X := Y) (Y := X) (by simp [hV c hc])
        (fun d hd => by simp [hV d (Finset.mem_of_mem_erase hd)]) (by simp) (by omega)
        (by simpa using hX) (by simp only [Finset.card_empty]; omega)
      rw [Finset.insert_erase hc] at hs
      refine hs.trans_eq ?_
      ring
    · have hcard := Finset.card_erase_add_one hc
      have hs := h.step (n := n) (fun k hk => ih k (by omega) h) (Finset.notMem_erase c U)
        (U := U.erase c) (V := V) (X := X) (Y := Y) (hU c hc)
        (fun d hd => hU d (Finset.mem_of_mem_erase hd)) hV (by omega) hY (by omega)
      rwa [Finset.insert_erase hc] at hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
