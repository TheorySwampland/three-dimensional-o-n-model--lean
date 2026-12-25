module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge.Definition

/-! The loss over an interval without wide records and the advance from one
wide record to a later one, non-gaussianity/summable/strict.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge

variable {b D : ℕ → ℝ} {η δ ε c : ℝ} {k r n : ℕ}

theorem drift_sum (h : ∀ j ≥ r, -ε ≤ D (j+1) - D j) (hn : r ≤ n) :
    -ε * ((n:ℝ) - r) ≤ D n - D r := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := h n hn
    push_cast
    linarith

theorem jump_loss (hb : ∀ j, 0 < b j) (hc : 0 < c) (hrn : r < n)
    (hl : level (5/2) b n ≤ level (5/2) b r)
    (hj : c * (4:ℝ)^(-((n:ℝ) - r + D n - D r)) * b r ≤ b n) :
    ((n:ℝ) - r) / 4 - |Real.logb 2 c| / 2 ≤ D n - D r := by
  have h4 : (4:ℝ)^(-((n:ℝ) - r + D n - D r)) = 2^(-2*((n:ℝ) - r + D n - D r)) := by
    rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  have hp : (0:ℝ) < 2^(-2*((n:ℝ) - r + D n - D r)) := Real.rpow_pos_of_pos two_pos _
  rw [h4] at hj
  have h := Real.logb_le_logb_of_le one_lt_two (mul_pos (mul_pos hc hp) (hb r)) hj
  rw [Real.logb_mul (mul_pos hc hp).ne' (hb r).ne', Real.logb_mul hc.ne' hp.ne',
    Real.logb_rpow two_pos (by norm_num)] at h
  have h2 := level_sub (b := b) (κ := 5/2) r n
  have h3 := neg_abs_le (Real.logb 2 c)
  have h5 : (0:ℝ) < (n:ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hrn)
  linarith

theorem gap_loss (hb : ∀ j, 0 < b j) (hδ : 0 < δ) (hε : ε ≤ 1) (hc : 0 < c) (hr : Wide b r)
    (drift : ∀ j ≥ r, -ε ≤ D (j+1) - D j)
    (jump : ∀ j ≥ r, D (j+1) - D j < δ →
      c * (4:ℝ)^(-((j:ℝ) - r + D j - D r)) * b r ≤ b j)
    (hn : r ≤ n) (hno : ∀ j, r < j → j < n → ¬ Wide b j) :
    min δ (1/4) * ((n:ℝ) - r) - (|Real.logb 2 c| / 2 + 5/4) ≤ D n - D r := by
  have ha := abs_nonneg (Real.logb 2 c)
  have h1 := min_le_left δ (1/4)
  have h2 := min_le_right δ (1/4)
  have h0 : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  induction n, hn using Nat.le_induction with
  | base => simp; linarith
  | succ n hn ih =>
    have hd := drift n hn
    push_cast
    rcases le_or_gt δ (D (n+1) - D n) with h | h
    · have := ih fun j hj hjn => hno j hj (by omega)
      linarith
    · rcases hn.eq_or_lt with rfl | hlt
      · simp only [add_sub_cancel_left, mul_one]
        linarith
      · have hl := level_le_of_gap (n := n) hr fun j hj hjn => hno j hj (by omega)
        have := jump_loss hb hc hlt hl (jump n hn h)
        have h5 : (0:ℝ) < (n:ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        nlinarith

/-- From a wide record the next one is reached with an increase of the fast
level or with a loss linear in the distance. -/
theorem advance (hb : ∀ j, 0 < b j) (hδ : 0 < δ) (hη : 0 < η) (hη' : η < 1/10) (hk : 1 ≤ k)
    (hc : 0 < c) (hr : Wide b r) {C₁ θ : ℝ} (hC : C₁ = |Real.logb 2 c| / 2 + 5/4)
    (hθ : θ = δ / (C₁+δ) * min δ (1/4) / 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hεθ : ε ≤ θ)
    (hεη : 2 / θ * ε ≤ η / 4)
    (drift : ∀ j ≥ r, -ε ≤ D (j+1) - D j)
    (jump : ∀ j ≥ r, D (j+1) - D j < δ →
      c * (4:ℝ)^(-((j:ℝ) - r + D j - D r)) * b r ≤ b j)
    (grow : D (r+1) - D r < δ → level (1+η) b r + η*k/2 ≤ level (1+η) b (r+k))
    (wide : ∀ n, ∃ j ≥ n, Wide b j) :
    ∃ s > r, Wide b s ∧
      η/4 * ((s:ℝ) - r) ≤ 2/θ * (D s - D r) + (level (1+η) b s - level (1+η) b r) ∧
      ∀ n, r ≤ n → n < s → min δ (1/4) * ((n:ℝ) - r) - (C₁ + 2*k) ≤ D n - D r := by
  have h0 : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  have h2 := min_le_right δ (1/4)
  have hC1 : 0 < C₁ := by rw [hC]; positivity
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hA : 0 < 2/θ := by positivity
  rcases lt_or_ge (D (r+1) - D r) δ with h | h
  · obtain ⟨s,hs,hm⟩ := Finset.exists_max_image (Finset.Icc r (r+k)) (level (5/2) b)
      ⟨r,by simp⟩
    obtain ⟨hs1,hs2⟩ := Finset.mem_Icc.mp hs
    have hw : Wide b s := by
      intro i hi
      rcases le_or_gt i r with hir | hir
      · exact (hr i hir).trans (hm r (by simp))
      · exact hm i (Finset.mem_Icc.mpr ⟨hir.le,hi.trans hs2⟩)
    have hs2' : (s:ℝ) ≤ r + k := by exact_mod_cast hs2
    have hs1' : (r:ℝ) ≤ s := Nat.cast_le.mpr hs1
    have hg := grow h
    have hB : η * k / 2 ≤ level (1+η) b s - level (1+η) b r := by
      have h3 := hm (r+k) (by simp)
      have h4 := level_sub (b := b) (κ := 5/2) s (r+k)
      have h5 := level_sub (b := b) (κ := 1+η) s (r+k)
      push_cast at h4 h5
      nlinarith
    have hlt : r < s := by
      refine lt_of_le_of_ne hs1 fun he => ?_
      subst he
      nlinarith
    refine ⟨s,hlt,hw,?_,fun n hn hns => ?_⟩
    · have hd := drift_sum drift hs1
      have h6 := mul_le_mul_of_nonneg_left hd hA.le
      have h7 := mul_le_mul_of_nonneg_right hεη (sub_nonneg.mpr hs1')
      nlinarith
    · have hd := drift_sum drift hn
      have hn1 : (0:ℝ) ≤ (n:ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr hn)
      have hn2 : (n:ℝ) - r ≤ k := by
        have : (n:ℝ) ≤ s := Nat.cast_le.mpr hns.le
        linarith
      nlinarith
  · classical
    have hex : ∃ s, r < s ∧ Wide b s := by
      obtain ⟨j,hj,hw⟩ := wide (r+1)
      exact ⟨j,hj,hw⟩
    let s := Nat.find hex
    obtain ⟨hs1,hs2⟩ : r < s ∧ Wide b s := Nat.find_spec hex
    have hno (j : ℕ) (hj : r < j) (hjs : j < s) : ¬ Wide b j :=
      fun hw => Nat.find_min hex hjs ⟨hj,hw⟩
    have hg0 : (0:ℝ) < (s:ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hs1)
    have hX1 := gap_loss hb hδ hε hc hr drift jump hs1.le hno
    rw [← hC] at hX1
    have hX2 : δ - ε * ((s:ℝ) - r) ≤ D s - D r := by
      have hd := drift_sum (r := r+1) (fun j hj => drift j (by omega)) hs1
      push_cast at hd
      linarith
    have hX : θ * ((s:ℝ) - r) ≤ D s - D r := by
      have ht0 : 0 < δ / (C₁+δ) := by positivity
      have ht1 : δ / (C₁+δ) * (C₁+δ) = δ := by field_simp
      have ht2 : δ / (C₁+δ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h3 := mul_le_mul_of_nonneg_left hX1 ht0.le
      have h4 := mul_le_mul_of_nonneg_left hX2 (sub_nonneg.mpr ht2)
      have h5 : 2 * θ = δ / (C₁+δ) * min δ (1/4) := by rw [hθ]; ring
      have h6 := mul_le_mul_of_nonneg_right hεθ hg0.le
      have h7 := mul_nonneg (mul_nonneg ht0.le hε0) hg0.le
      nlinarith
    refine ⟨s,hs1,hs2,?_,fun n hn hns => ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left hX hA.le
      have h4 : 2/θ * (θ * ((s:ℝ) - r)) = 2 * ((s:ℝ) - r) := by field_simp
      have h5 := hs2 r hs1.le
      have h6 := level_sub (b := b) (κ := 5/2) r s
      have h7 := level_sub (b := b) (κ := 1+η) r s
      nlinarith
    · have := gap_loss hb hδ hε hc hr drift jump hn fun j hj hjn => hno j hj (hjn.trans hns)
      rw [← hC] at this
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge
end
