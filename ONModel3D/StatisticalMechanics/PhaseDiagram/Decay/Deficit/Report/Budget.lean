module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Step

/-! The decrease of a posterior covariance along the reports, exactly and as an
inequality, with the supermartingale property and the budget of the products of two
responses. See non-gaussianity/positive/active.md, the closing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {F G : Ω → ℝ}

theorem Protocol.known_loss (i : Fin K) : Known i.val (P.loss q μ F G i) := fun ξ ξ' h => by
  simp only [Protocol.loss]
  rw [P.adapted i ξ ξ' h, P.known_cov ξ ξ' h, P.known_cov ξ ξ' h, P.known_signal i ξ ξ' h]

variable [IsProbabilityMeasure μ]

theorem Protocol.loss_le (hq : Regular q μ) (i : Fin K) (ξ : Record K)
    (h : 0 ≤ P.cov q μ i.val F (q (P.site i)) ξ * P.cov q μ i.val G (q (P.site i)) ξ) :
    P.gain i ξ ^ 2 * (P.cov q μ i.val F (q (P.site i)) ξ *
      P.cov q μ i.val G (q (P.site i)) ξ) ≤ P.loss q μ F G i ξ := by
  have h1 : P.gain i ξ ^ 2 * P.signal q μ i ξ ^ 2 < 1 := by
    have h2 := abs_le.mp (P.abs_signal_le hq i ξ)
    have h3 := P.nonneg i ξ
    have h4 := P.le_half i ξ
    have h5 : P.signal q μ i ξ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (P.gain i ξ)]
  rw [Protocol.loss, le_div_iff₀ (by linarith)]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) h) (by
    linarith [mul_nonneg (sq_nonneg (P.gain i ξ)) (sq_nonneg (P.signal q μ i ξ))])

theorem Protocol.loss_nonneg (hq : Regular q μ) (i : Fin K) (ξ : Record K)
    (h : 0 ≤ P.cov q μ i.val F (q (P.site i)) ξ * P.cov q μ i.val G (q (P.site i)) ξ) :
    0 ≤ P.loss q μ F G i ξ :=
  (mul_nonneg (sq_nonneg _) h).trans (P.loss_le hq i ξ h)

/-- The exact decrease of a covariance between two times. -/
theorem Protocol.cov_sum (hq : Regular q μ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ) (hkl : k ≤ l) (hl : l ≤ K) (ξ : Record K) :
    P.cond q μ k (fun ξ _ => P.cov q μ l F G ξ) ξ +
      ∑ i : Fin K with k ≤ i.val ∧ i.val < l, P.cond q μ k (fun ξ _ => P.loss q μ F G i ξ) ξ =
        P.cov q μ k F G ξ := by
  induction l, hkl using Nat.le_induction with
  | base =>
    rw [P.cond_record hq P.known_cov, Finset.filter_false_of_mem fun i _ => by omega,
      Finset.sum_empty, add_zero]
  | succ l hkl ih =>
    have h1 : Finset.univ.filter (fun i : Fin K => k ≤ i.val ∧ i.val < l+1) =
        insert ⟨l, hl⟩ (Finset.univ.filter fun i : Fin K => k ≤ i.val ∧ i.val < l) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_insert (by simp), ← add_assoc, ← ih (by omega)]
    refine congrArg (· + _) ?_
    rw [← P.cond_add hq (fun _ => integrable_const _) (fun _ => integrable_const _),
      ← P.cond_cond hq hkl (Φ := fun ξ _ => P.cov q μ (l+1) F G ξ + P.loss q μ F G ⟨l, hl⟩ ξ)]
    refine P.cond_congr fun η _ _ => ?_
    rw [P.cond_add hq (fun _ => integrable_const _) (fun _ => integrable_const _),
      P.cond_record hq (P.known_loss ⟨l, hl⟩), P.cov_step hq ⟨l, hl⟩ hF hG hFG]
    ring

/-- A covariance whose responses have the same sign decreases in the mean. -/
theorem Protocol.cov_antitone (hq : Regular q μ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ) (hkl : k ≤ l) (hl : l ≤ K)
    (h : ∀ (i : Fin K) ξ, 0 ≤ P.cov q μ i.val F (q (P.site i)) ξ *
      P.cov q μ i.val G (q (P.site i)) ξ) (ξ : Record K) :
    P.cond q μ k (fun ξ _ => P.cov q μ l F G ξ) ξ ≤ P.cov q μ k F G ξ := by
  rw [← P.cov_sum hq hF hG hFG hkl hl ξ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    P.cond_nonneg hq fun ξ _ => P.loss_nonneg hq i ξ (h i ξ))

theorem Protocol.cov_zero (hq : Regular q μ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ) (ξ : Record K) : P.cov q μ 0 F G ξ =
      (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * ∫ ω, G ω ∂μ := by
  rw [Protocol.cov, P.cond_posterior hq hF, P.cond_posterior hq hG, P.cond_posterior hq hFG]
  simp [Protocol.mass_zero, Protocol.like_zero]

/-- The products of the responses of two readings from the time `k` to the time `l` are paid
by the covariance at the time `k`. -/
theorem Protocol.budget (hq : Regular q μ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : Integrable (fun ω => F ω * G ω) μ) (hkl : k ≤ l) (hl : l ≤ K)
    (h : ∀ (i : Fin K) ξ, 0 ≤ P.cov q μ i.val F (q (P.site i)) ξ *
      P.cov q μ i.val G (q (P.site i)) ξ) (he : ∀ ξ, 0 ≤ P.cov q μ l F G ξ) (ξ : Record K) :
    P.cond q μ k (fun ξ _ => ∑ i : Fin K with k ≤ i.val ∧ i.val < l, P.gain i ξ ^ 2 *
      (P.cov q μ i.val F (q (P.site i)) ξ * P.cov q μ i.val G (q (P.site i)) ξ)) ξ ≤
        P.cov q μ k F G ξ := by
  rw [← P.cov_sum hq hF hG hFG hkl hl ξ, P.cond_sum hq _ fun _ _ _ => integrable_const _]
  refine (Finset.sum_le_sum fun i _ => P.cond_mono hq (fun _ => integrable_const _)
    (fun _ => integrable_const _) fun ξ _ => P.loss_le hq i ξ (h i ξ)).trans ?_
  exact le_add_of_nonneg_left (P.cond_nonneg hq fun ξ _ => he ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
