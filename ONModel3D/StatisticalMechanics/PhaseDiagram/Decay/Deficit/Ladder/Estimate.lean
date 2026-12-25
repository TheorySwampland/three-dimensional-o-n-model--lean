module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table

/-! The cubic remainder of one report in terms of the size of the signals, for moments
which are bounded by a fixed constant. See positive/change.md (3) and positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

theorem ell_parted_le (c : ℕ → ℝ) {m : Series J ℝ} {M : ℝ} (hM : 1 ≤ M) (h : ell m ≤ M) :
    ell (parted c m) ≤ partedBound c J * M ^ Fintype.card J := by
  rw [ell, partedBound, sum_mul]
  refine sum_le_sum fun B _ => ?_
  rw [parted, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_prod π.parts m).trans_le ?_
  calc ∏ A ∈ π.parts, |m A| ≤ ∏ _A ∈ π.parts, M :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A _ => (abs_le_ell m A).trans h
    _ = M ^ #π.parts := prod_const _
    _ ≤ M ^ Fintype.card J := pow_le_pow_right₀ hM
        (π.card_parts_le_card.trans (card_le_univ B))

/-- The factors which remove cumulants are bounded in terms of the moments. -/
theorem exists_removal_bound (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C, 1 ≤ C ∧ ∀ M : Series J ℝ,
    ell M ≤ C₁ → ell (expo (-loga M)) ≤ C ∧
      ∀ (p : Finset J → Prop) [DecidablePred p], ell (expo (-cut p (loga M))) ≤ C := by
  obtain ⟨L,hL⟩ : ∃ L, ∀ M : Series J ℝ, ell M ≤ C₁ → ell (loga M) ≤ L :=
    ⟨_, fun M hM => (congrArg ell (loga_eq_parted M)).trans_le (ell_parted_le _ hC₁ hM)⟩
  have h1 : 1 ≤ 1 + |L| := le_add_of_nonneg_right (abs_nonneg L)
  obtain ⟨C,hC⟩ : ∃ C, ∀ m : Series J ℝ, ell m ≤ 1 + |L| → ell (expo m) ≤ C :=
    ⟨_, fun m hm => (congrArg ell (expo_eq_parted m)).trans_le (ell_parted_le _ h1 hm)⟩
  have key (m : Series J ℝ) (hm : ell m ≤ L) : ell (expo (-m)) ≤ 1 + |C| := by
    refine (hC _ ?_).trans ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
    rw [ell_neg]
    linarith [le_abs_self L]
  refine ⟨1 + |C|, le_add_of_nonneg_right (abs_nonneg C), fun M hM => ?_⟩
  exact ⟨key _ (hL M hM), fun p _ => key _ ((ell_cut_le p _).trans (hL M hM))⟩

/-- The step of a corrected table with explicit sizes: `a` and `a'` bound the means of the
two signals, `n` the total mass of the table. -/
theorem table_estimate (hp : Hereditary p) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C, 0 < C ∧
    ∀ {y ρ a a' n : ℝ} {M Mr N Nr : Series J ℝ}, y^2 = 1 → M ∅ = 1 → Mr ∅ = ρ → ell M ≤ C₁ →
      ell Mr ≤ C₁ * a → |ρ| ≤ a → ell N ≤ C₁ * n → ell Nr ≤ C₁ * a' → 0 ≤ a' → 0 ≤ n →
        C * (a + a') ≤ 1/4 →
          ell (corrected p (after y ρ M Mr) (after y ρ N Nr) - (corrected p M N +
            const (y-ρ) * noiseTerm p ρ M Mr N Nr - driftTerm p ρ M Mr N Nr)) ≤
              C * ((a + a')^3 * (1 + n)) := by
  obtain ⟨C₂,hC₂,h2⟩ := exists_removal_bound (J := J) C₁ hC₁
  obtain ⟨C₃,hC₃,h3⟩ := table_step p hp
  let c : ℝ := 2 * (C₂ * C₁)
  have hc : 1 ≤ c := by nlinarith [mul_le_mul hC₂ hC₁ zero_le_one (by linarith)]
  have hc0 : 0 < c := by linarith
  refine ⟨c + C₃ * (c^3 * c), by positivity, fun {y ρ a a' n M Mr N Nr} hy hM hr hM1 hMr hρ hN hNr
    ha' hn hsmall => ?_⟩
  obtain ⟨h4,h5⟩ := h2 M hM1
  have ha : 0 ≤ a := (abs_nonneg ρ).trans hρ
  have hle : a ≤ a + a' := by linarith
  have h6 : ell (slope ρ M Mr) ≤ c * (a + a') := by
    calc ell (slope ρ M Mr) ≤ C₂ * (C₁ * a + a * C₁) := by
          refine (ell_mul_le _ _).trans (mul_le_mul h4 ?_ (ell_nonneg _) (by linarith))
          rw [sub_eq_add_neg]
          refine (ell_add_le _ _).trans (add_le_add hMr ?_)
          rw [ell_neg, ell_const_mul]
          exact mul_le_mul hρ hM1 (ell_nonneg M) ha
      _ = c * a := by simp only [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hc0.le
  have h7 : ell (corrected p M N) ≤ c * (1 + n) := by
    refine (ell_mul_le _ _).trans ((mul_le_mul (h5 p) hN (ell_nonneg _) (by linarith)).trans ?_)
    have h8 : 0 ≤ C₂ * C₁ := by positivity
    simp only [c]
    nlinarith [mul_nonneg h8 hn]
  have h8 : ell (corrected p M Nr - const ρ * corrected p M N) ≤ c * (a+a') * (c * (1 + n)) := by
    rw [sub_eq_add_neg]
    refine (ell_add_le _ _).trans ?_
    rw [ell_neg, ell_const_mul]
    have h9 : ell (corrected p M Nr) ≤ C₂ * (C₁ * a') :=
      (ell_mul_le _ _).trans (mul_le_mul (h5 p) hNr (ell_nonneg _) (by linarith))
    have h10 : |ρ| * ell (corrected p M N) ≤ a * (c * (1+n)) :=
      mul_le_mul hρ h7 (ell_nonneg _) ha
    have h11 : C₂ * (C₁ * a') ≤ c * a' := by
      simp only [c]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C₂) (by linarith : 0 ≤ C₁)) ha']
    have h12 : 1 ≤ c * (1+n) := by nlinarith [mul_nonneg hc0.le hn]
    have h13 : c * a' ≤ c * a' * (c * (1+n)) := le_mul_of_one_le_right (by positivity) h12
    have h14 : a * (c * (1+n)) ≤ c * a * (c * (1+n)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha hc) (by positivity)
    nlinarith
  have hs : 0 ≤ a + a' := by linarith
  have h9 : c * (a + a') ≤ (c + C₃ * (c^3 * c)) * (a + a') :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs
  have h10 := h3 hy hM hr (hρ.trans (hle.trans (le_mul_of_one_le_left hs hc)))
    (h9.trans hsmall) h6 h7 h8
  refine h10.trans ?_
  have h11 : C₃ * ((c * (a+a'))^3 * (c * (1+n))) = C₃ * (c^3 * c) * ((a+a')^3 * (1+n)) := by ring
  rw [h11]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc0.le) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
