module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Clock

/-! The two forms of the adjoint estimate: the squares of the responses of a reading of the
whole record along a clock, non-gaussianity/positive/active.md (2), and the change of the
posterior mean of a function of the configuration, discovery/tilt/clock.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Record K → Ω → ℝ} {A : Finset V}
  {I : Finset (Fin K)} {w : V → ℝ} {χ : Fin K → ℝ} {u : ℝ}

/-- The dual reading of a clock. The reading `F` may use the whole record. -/
theorem Protocol.dual_clock (hq : Regular q μ) (hA : Attractive P q μ A)
    (hc : Clock P q μ A I w χ u) (hk : ∀ i ∈ I, k ≤ i.val) (hu : 0 ≤ u)
    (hF : ∀ ξ, MemLp (F ξ) 2 μ) (ξ : Record K) :
    ∑ i ∈ I, P.cond q μ k (fun ξ _ => P.gain i ξ ^ 2 *
      P.response q μ i.val F (P.site i) ξ ^ 2) ξ ≤ u * P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ := by
  have hF1 (ξ : Record K) : Integrable (F ξ) μ := (hF ξ).integrable one_le_two
  let b (i : Fin K) (ξ : Record K) : ℝ := P.gain i ξ * P.response q μ i.val F (P.site i) ξ
  have hb (i : Fin K) : Known i.val (b i) := (P.adapted i).comp₂ P.known_response (· * ·)
  let W (ξ : Record K) (ω : Ω) : ℝ :=
    ∑ i ∈ I, b i ξ * P.gain i ξ * P.centre q μ i.val (P.site i) ξ ω
  have hW (ξ : Record K) : AEStronglyMeasurable (W ξ) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (P.centre_measurable hq i.val (P.site i) ξ).const_mul _
  have hW' (ξ : Record K) (ω : Ω) : |W ξ ω| ≤ ∑ i ∈ I, |b i ξ * P.gain i ξ| * 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.abs_centre_le hq _ _ ξ ω) (abs_nonneg _)
  have hFW (ξ : Record K) : Integrable (fun ω => F ξ ω * W ξ ω) μ :=
    (hF1 ξ).mul_bdd (hW ξ) (ae_of_all _ (hW' ξ))
  have hW2 (ξ : Record K) : Integrable (fun ω => W ξ ω ^ 2) μ :=
    (MemLp.of_bound (hW ξ) _ (ae_of_all _ (hW' ξ))).integrable_sq
  set S := ∑ i ∈ I, P.cond q μ k (fun ξ _ => b i ξ ^ 2) ξ with hS
  have h1 : P.cond q μ k (fun ξ ω => F ξ ω * W ξ ω) ξ = S := by
    have h2 : (fun ξ ω => F ξ ω * W ξ ω) = fun ξ ω => ∑ i ∈ I, b i ξ * P.gain i ξ *
        (F ξ ω * P.centre q μ i.val (P.site i) ξ ω) := by
      funext ξ ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, P.cond_sum hq _ fun i _ ξ => (P.integrable_centre hq _ _ ξ (hF1 ξ)).const_mul _, hS]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.cond_tower hq (hk i hi) ((hb i).comp₂ (P.adapted i) (· * ·))]
    refine P.cond_congr fun ξ' _ _ => ?_
    rw [← P.response_eq hq hF1]
    simp only [b]
    ring
  have h3 := P.cond_mul_sq_le (k := k) (ξ := ξ) hq (fun ξ => (hF ξ).integrable_sq) hW2 hFW
  rw [h1] at h3
  have h4 := P.clock_le hq hA hc hk hb ξ
  have hF0 : 0 ≤ P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ :=
    P.cond_nonneg hq fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => P.cond_nonneg hq fun _ _ => sq_nonneg _
  have h5 : S * S ≤ u * P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ * S := by
    have h6 := mul_le_mul_of_nonneg_left h4 hF0
    linarith
  have h7 : S ≤ u * P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg hu hF0
    · exact le_of_mul_le_mul_right h5 h
  simpa only [hS, b, mul_pow] using h7

/-- The mean square of the change of a posterior mean is the decrease of the variance. -/
theorem Protocol.cond_change (hq : Regular q μ) {G : Ω → ℝ} (hG : MemLp G 2 μ) (hkl : k ≤ l)
    (hl : l ≤ K) (ξ : Record K) :
    P.cond q μ k (fun ξ _ => (P.cond q μ l (fun _ => G) ξ - P.cond q μ k (fun _ => G) ξ) ^ 2) ξ =
      ∑ i : Fin K with k ≤ i.val ∧ i.val < l,
        P.cond q μ k (fun ξ _ => P.loss q μ G G i ξ) ξ := by
  have hG1 : Integrable G μ := hG.integrable one_le_two
  have hG2 : Integrable (fun ω => G ω * G ω) μ := by simpa only [sq] using hG.integrable_sq
  have h1 := P.cov_sum hq hG1 hG1 hG2 hkl hl ξ
  have h2 : P.cond q μ k (fun ξ _ => P.cov q μ l G G ξ) ξ =
      P.cond q μ k (fun _ ω => G ω * G ω) ξ -
        P.cond q μ k (fun ξ _ => P.cond q μ l (fun _ => G) ξ * P.cond q μ l (fun _ => G) ξ) ξ := by
    simp only [Protocol.cov]
    rw [P.cond_sub hq (fun _ => integrable_const _) fun _ => integrable_const _,
      P.cond_cond hq hkl]
  have h3 : (fun ξ (_ : Ω) => (P.cond q μ l (fun _ => G) ξ - P.cond q μ k (fun _ => G) ξ) ^ 2) =
      fun ξ _ => (P.cond q μ l (fun _ => G) ξ * P.cond q μ l (fun _ => G) ξ +
        P.cond q μ k (fun _ => G) ξ * P.cond q μ k (fun _ => G) ξ) -
          2 * P.cond q μ k (fun _ => G) ξ * P.cond q μ l (fun _ => G) ξ := by
    funext ξ _
    ring
  have hk : Known k (P.cond q μ k fun _ => G) := P.known_cond
  rw [h3, P.cond_sub hq (fun _ => integrable_const _) fun _ => integrable_const _,
    P.cond_add hq (fun _ => integrable_const _) fun _ => integrable_const _,
    P.cond_record hq (hk.comp fun t => t * t), P.cond_mul (hk.comp fun t => 2 * t),
    P.cond_cond hq hkl]
  rw [h2, Protocol.cov] at h1
  linarith

/-- Along a clock the posterior mean of a function of the configuration changes little. -/
theorem Protocol.adjoint (hq : Regular q μ) (hA : Attractive P q μ A)
    (hc : Clock P q μ A (univ.filter fun i : Fin K => k ≤ i.val ∧ i.val < l) w χ u)
    (hu : 0 ≤ u) {G : Ω → ℝ} (hG : MemLp G 2 μ) (hkl : k ≤ l) (hl : l ≤ K) (ξ : Record K) :
    P.cond q μ k (fun ξ _ => (P.cond q μ l (fun _ => G) ξ - P.cond q μ k (fun _ => G) ξ) ^ 2) ξ ≤
      2 * u * P.cov q μ k G G ξ := by
  have hG1 : Integrable G μ := hG.integrable one_le_two
  have hG2 : Integrable (fun ω => G ω * G ω) μ := by simpa only [sq] using hG.integrable_sq
  have hk : Known k (P.cond q μ k fun _ => G) := P.known_cond
  let F (ξ : Record K) (ω : Ω) : ℝ := G ω - P.cond q μ k (fun _ => G) ξ
  have hF (ξ : Record K) : MemLp (F ξ) 2 μ := hG.sub (memLp_const _)
  have h1 := P.dual_clock (F := F) hq hA hc (fun i hi => (Finset.mem_filter.mp hi).2.1) hu hF ξ
  have h2 : P.cond q μ k (fun ξ ω => F ξ ω ^ 2) ξ = P.cov q μ k G G ξ := by
    have h : (fun ξ ω => F ξ ω ^ 2) = fun ξ ω => (G ω * G ω +
        P.cond q μ k (fun _ => G) ξ * P.cond q μ k (fun _ => G) ξ) -
          2 * P.cond q μ k (fun _ => G) ξ * G ω := by
      funext ξ ω
      simp only [F]
      ring
    rw [h, P.cond_sub (Φ := fun ξ ω => G ω * G ω +
        P.cond q μ k (fun _ => G) ξ * P.cond q μ k (fun _ => G) ξ) hq
        (fun _ => hG2.add (integrable_const _)) (fun _ => hG1.const_mul _),
      P.cond_add hq (fun _ => hG2) (fun _ => integrable_const _),
      P.cond_record hq (hk.comp fun t => t * t), P.cond_mul (hk.comp fun t => 2 * t),
      Protocol.cov]
    ring
  rw [h2] at h1
  rw [P.cond_change hq hG hkl hl]
  have h3 : ∑ i : Fin K with k ≤ i.val ∧ i.val < l,
      P.cond q μ k (fun ξ _ => P.loss q μ G G i ξ) ξ ≤
        2 * ∑ i : Fin K with k ≤ i.val ∧ i.val < l, P.cond q μ k (fun ξ _ =>
          P.gain i ξ ^ 2 * P.response q μ i.val F (P.site i) ξ ^ 2) ξ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hki := (Finset.mem_filter.mp hi).2.1
    rw [← P.cond_smul]
    refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
      fun η _ => ?_
    have h4 : P.response q μ i.val F (P.site i) η = P.cov q μ i.val G (q (P.site i)) η := by
      have h5 : (fun ξ ω => F ξ ω * q (P.site i) ω) = fun ξ ω => G ω * q (P.site i) ω -
          P.cond q μ k (fun _ => G) ξ * q (P.site i) ω := by
        funext ξ ω
        simp only [F]
        ring
      rw [Protocol.response, h5, P.cond_sub hq (fun _ => hq.integrable_mul _ hG1)
        (fun _ => (hq.integrable _).const_mul _), P.cond_mul (hk.mono hki),
        P.cond_sub (Φ := fun _ => G) hq (fun _ => hG1) (fun _ => integrable_const _),
        P.cond_record hq (hk.mono hki), Protocol.cov]
      ring
    rw [h4]
    have h6 : P.gain i η ^ 2 * P.signal q μ i η ^ 2 ≤ 1/2 := by
      have h7 : P.signal q μ i η ^ 2 ≤ 1 := by
        have h := abs_le.mp (P.abs_signal_le hq i η)
        nlinarith
      have h8 : P.gain i η ^ 2 ≤ 1/2 := by nlinarith [P.nonneg i η, P.le_half i η]
      exact (mul_le_of_le_one_right (sq_nonneg _) h7).trans h8
    rw [Protocol.loss, div_le_iff₀ (by linarith), ← sq]
    have h9 : 0 ≤ P.gain i η ^ 2 * P.cov q μ i.val G (q (P.site i)) η ^ 2 := by positivity
    nlinarith
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
