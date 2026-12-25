module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Pair

/-! Two opposite double labels among complete dipoles, reconnect/power.md, 每轮第二张表的费用.
The second table is the pair of dipoles at the two centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C O : Type} [DecidableEq C] [DecidableEq O]
  {F : Multiset (C ⊕ O) → Multiset (C ⊕ O) → ℝ} {s : C → Bool}
  {a B : C → ℝ} {K η : ℝ} {m : ℕ}

/-- Two opposite double labels with their auxiliary labels. -/
theorem Dipolar.twin (h : Dipolar F s a B K η m) {c d : C} (hc : s c = true) (hd : s d = false)
    {S : Finset C} (hcS : c ∉ S) (hdS : d ∉ S) (hS : S.card + 3 ≤ m) :
    F (.inl c ::ₘ .inl c ::ₘ .inl d ::ₘ dip O S) (.inl c ::ₘ .inl d ::ₘ .inl d ::ₘ dip O S) ≤
      16 * (m : ℝ) ^ 6 * K ^ 2 * (B c * B d * (a c * a d) * ∏ e ∈ S, a e ^ 2) := by
  have hcd : c ≠ d := by rintro rfl; simp [hc] at hd
  have hK := h.one_le
  have hBc := h.double_nonneg c
  have hBd := h.double_nonneg d
  have hac := h.pos c
  have had := h.pos d
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp : 0 < ∏ e ∈ S, a e := Finset.prod_pos fun c _ => h.pos c
  have hcd' : c ∉ insert d S := by simp [hcd, hcS]
  let V := (2 * (m : ℝ) ^ 2 * K) ^ 2 * (B c * B d * (a c ^ 3 * a d ^ 3) * (∏ e ∈ S, a e) ^ 2)
  have hx := h.swap {.inl c, .inl d} {.inl c, .inl d} (dip O S) (.inl d ::ₘ dip O S) 0 0 (.inl c)
    (V := V) (by unfold V; positivity) (by simp; omega) (by
      intro y hy
      simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · have h1 := h.distinct (insert c (insert d S)) (.inl c ::ₘ .inl d ::ₘ dip O S)
          (by rw [Finset.card_insert_of_notMem hcd', Finset.card_insert_of_notMem hdS]; omega)
          (by simp only [Multiset.card_cons, card_dip]; omega)
        have h2 := h.mirror c d hc hd
        rw [dip_insert hcd', dip_insert hdS, Finset.prod_insert hcd', Finset.prod_insert hdS] at h1
        simp only [Multiset.map_cons, Multiset.prod_cons, prod_dip, weight] at h1
        rw [Multiset.erase_cons_head]
        have e1 : (.inl c ::ₘ .inl d ::ₘ .inl c ::ₘ 0 : Multiset (C ⊕ O)) =
            {.inl c, .inl c, .inl d} := by
          rw [Multiset.cons_swap (Sum.inl d) (Sum.inl c)]
          rfl
        rw [e1]
        refine (mul_le_mul h1 h2 (h.nonneg _ _) (by positivity)).trans ?_
        have hq : 2 * K ≤ (2 * (m : ℝ) ^ 2 * K) ^ 2 := by
          have h1 : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm
          have h3 : 2 * K ≤ 2 * (m : ℝ) ^ 2 * K := by nlinarith
          nlinarith
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hq
          (show 0 ≤ B c * B d * (a c ^ 3 * a d ^ 3) * (∏ e ∈ S, a e) ^ 2 by positivity))
        ring
      · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy
        have hk : k ∈ S := hk
        have hkd : (.inl k : C ⊕ O) ≠ .inl d := fun h => hdS (Sum.inl.inj h ▸ hk)
        rw [Multiset.erase_cons_tail _ hkd.symm]
        have e0 : (dip O S).erase (.inl k) = dip O (S.erase k) := by
          rw [← dip_erase hk, Multiset.erase_cons_head]
        have hcT : c ∉ S.erase k := fun h => hcS (Finset.mem_of_mem_erase h)
        have hdT : d ∉ insert c (S.erase k) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hcd.symm, fun h => hdS (Finset.mem_of_mem_erase h)⟩
        have hcard := Finset.card_erase_add_one hk
        have h1 := h.flip.single (c := d) (by simp [hd]) hdT (.inl c ::ₘ dip O S)
          (by rw [Finset.card_insert_of_notMem hcT]; omega)
          (by simp only [Multiset.card_cons, card_dip]; omega)
        have h2 := h.single hc (T := {d}) (by simp [hcd]) {.inl d, .inl k}
          (by simp; omega) (by simp; omega)
        have hkp := Finset.mul_prod_erase S a hk
        have hak := h.pos k
        have hpk : 0 < ∏ e ∈ S.erase k, a e := Finset.prod_pos fun c _ => h.pos c
        rw [dip_insert hcT, Finset.prod_insert hcT] at h1
        simp only [Multiset.map_cons, Multiset.prod_cons, prod_dip, weight,
          Multiset.insert_eq_cons, Multiset.map_singleton, Multiset.prod_singleton,
          Finset.prod_singleton] at h1 h2
        rw [e0, Multiset.cons_swap (Sum.inl c) (Sum.inl d) (dip O S),
          Multiset.cons_swap (Sum.inl c) (Sum.inl d) (Sum.inl d ::ₘ _),
          Multiset.cons_swap (Sum.inl c) (Sum.inl d) (dip O (S.erase k)),
          Multiset.cons_swap (Sum.inl d) (Sum.inl c) 0]
        have h3 := mul_le_mul h1 h2 (h.nonneg _ _) (by positivity)
        refine (le_of_eq ?_).trans (h3.trans_eq ?_)
        · simp [dip]
        · unfold V
          rw [← hkp]
          ring) (by simp)
  have hq := h.dipoles {c, d} (by rw [Finset.card_pair hcd]; omega)
  have e2 : dip O {c, d} = ({.inl c, .inl d} : Multiset (C ⊕ O)) := by
    rw [dip_insert (by simpa using hcd)]
    simp [dip]
  rw [e2, Finset.prod_pair hcd] at hq
  have e3 : ({.inl c, .inl d} + .inl c ::ₘ dip O S : Multiset (C ⊕ O)) =
      .inl c ::ₘ .inl c ::ₘ .inl d ::ₘ dip O S := by
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [Multiset.cons_swap (Sum.inl d) (Sum.inl c)]
  have e4 : ({.inl c, .inl d} + .inl d ::ₘ dip O S : Multiset (C ⊕ O)) =
      .inl c ::ₘ .inl d ::ₘ .inl d ::ₘ dip O S := by
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  rw [e3, e4, add_zero] at hx
  have hy := (mul_le_mul_of_nonneg_left hq (h.nonneg _ _)).trans hx
  refine le_of_mul_le_mul_right (hy.trans_eq ?_) (show 0 < 1 / 4 * (a c ^ 2 * a d ^ 2) by positivity)
  unfold V
  rw [Finset.prod_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
