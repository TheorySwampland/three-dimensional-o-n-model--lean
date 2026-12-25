module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mean
import Mathlib.Tactic.FieldSimp

/-! The exact change of the conditional means and covariances under one binary report, the
discrete form of the innovation formula in non-gaussianity/positive/active.md. There is no
remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {Φ : Record K → Ω → ℝ} {F G : Ω → ℝ}

theorem Protocol.known_cov : Known k (P.cov q μ k F G) := fun ξ ξ' h => by
  simp only [Protocol.cov]
  rw [P.known_cond ξ ξ' h, P.known_cond ξ ξ' h, P.known_cond ξ ξ' h]

/-- The posterior mean of the signal read in the step `i`. -/
def Protocol.signal (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (i : Fin K)
    (ξ : Record K) : ℝ := P.cond q μ i.val (fun _ => q (P.site i)) ξ

theorem Protocol.known_signal (i : Fin K) : Known i.val (P.signal q μ i) := P.known_cond

variable [IsProbabilityMeasure μ]

theorem Protocol.abs_signal_le (hq : Regular q μ) (i : Fin K) (ξ : Record K) :
    |P.signal q μ i ξ| ≤ 1 :=
  (P.abs_cond_le hq fun _ => hq.integrable _).trans
    (P.cond_le hq (fun _ => (hq.integrable _).abs) fun _ ω => hq.bound _ ω)

theorem Protocol.factor_pos (hq : Regular q μ) (i : Fin K) (ξ : Record K) (b : Bool) :
    0 < 1 + P.gain i ξ * sign b * P.signal q μ i ξ :=
  (by norm_num : (0:ℝ) < 1/2).trans_le
    (factor_mem (P.nonneg i ξ) (P.le_half i ξ) (P.abs_signal_le hq i ξ) b).1

omit [IsProbabilityMeasure μ] in
theorem Protocol.integral_succ (hq : Regular q μ) (i : Fin K) (hF : Integrable F μ) :
    ∫ ω, F ω * P.like q (i.val+1) ξ ω ∂μ = ∫ ω, F ω * P.like q i.val ξ ω ∂μ +
      P.gain i ξ * sign (ξ i) * ∫ ω, F ω * q (P.site i) ω * P.like q i.val ξ ω ∂μ := by
  rw [← integral_const_mul, ← integral_add (P.integrable_mul hq _ ξ hF)
    ((P.integrable_mul hq _ ξ (hq.integrable_mul _ hF)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [P.like_succ i]
  ring

/-- The posterior mean after one more report. -/
theorem Protocol.cond_next (hq : Regular q μ) (i : Fin K) (hF : Integrable F μ) :
    P.cond q μ (i.val+1) (fun _ => F) ξ * (1 + P.gain i ξ * sign (ξ i) * P.signal q μ i ξ) =
      P.cond q μ i.val (fun _ => F) ξ +
        P.gain i ξ * sign (ξ i) * P.cond q μ i.val (fun _ ω => F ω * q (P.site i) ω) ξ := by
  have h1 := P.mass_pos hq i.val ξ
  have h2 := P.mass_pos hq (i.val+1) ξ
  have h3 := P.integral_succ (ξ := ξ) hq i (integrable_const (1:ℝ))
  simp only [one_mul] at h3
  change P.mass q μ (i.val+1) ξ = P.mass q μ i.val ξ + _ at h3
  rw [Protocol.signal, P.cond_posterior hq hF, P.cond_posterior hq hF,
    P.cond_posterior hq (hq.integrable _), P.cond_posterior hq (hq.integrable_mul _ hF),
    P.integral_succ hq i hF]
  have h4 : 1 + P.gain i ξ * sign (ξ i) * ((∫ ω, q (P.site i) ω * P.like q i.val ξ ω ∂μ) /
      P.mass q μ i.val ξ) = P.mass q μ (i.val+1) ξ / P.mass q μ i.val ξ := by
    rw [h3]
    field_simp
  rw [h4]
  field_simp

/-- The increment of a posterior mean. -/
theorem Protocol.cond_step (hq : Regular q μ) (i : Fin K) (hF : Integrable F μ) :
    P.cond q μ (i.val+1) (fun _ => F) ξ - P.cond q μ i.val (fun _ => F) ξ =
      P.gain i ξ * sign (ξ i) * P.cov q μ i.val F (q (P.site i)) ξ /
        (1 + P.gain i ξ * sign (ξ i) * P.signal q μ i ξ) := by
  rw [eq_div_iff (P.factor_pos hq i ξ (ξ i)).ne', sub_mul, P.cond_next hq i hF, Protocol.cov]
  simp only [Protocol.signal]
  ring

omit [IsProbabilityMeasure μ] in
/-- The conditional mean of a report times a quantity known before it. -/
theorem Protocol.cond_sign (hq : Regular q μ) (i : Fin K)
    (hΦ : ∀ ω, Known i.val fun ξ => Φ ξ ω) (hi : ∀ ξ, Integrable (Φ ξ) μ) :
    P.cond q μ i.val (fun ξ ω => sign (ξ i) * Φ ξ ω) ξ =
      P.gain i ξ * P.cond q μ i.val (fun ξ ω => Φ ξ ω * q (P.site i) ω) ξ := by
  rw [← P.cond_mul (P.adapted i), P.cond_eq, P.cond_eq]
  have hi1 (ξ : Record K) := (hi ξ).const_mul (sign (ξ i))
  have hi2 (ξ : Record K) := (hq.integrable_mul (P.site i) (hi ξ)).const_mul (P.gain i ξ)
  rw [P.sum_integral hq (Nat.le_succ i.val) i.isLt (fun ω =>
      (known_sign (Nat.lt_succ_self _)).comp₂ ((hΦ ω).mono (Nat.le_succ _)) (· * ·)) hi1,
    P.sum_integral hq le_rfl i.isLt.le (fun ω => (P.adapted i).comp₂
      ((hΦ ω).comp (· * q (P.site i) ω)) (· * ·)) hi2,
    ← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq _ ξ' (hi1 ξ'),
    ← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq _ ξ' (hi2 ξ')]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  have h := sum_sign (k := i.val) (i := i) le_rfl
    ((hΦ ω).comp₂ (P.known_like (q := q) ω) (· * ·)) ξ
  simp only
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  rw [P.like_succ i]
  linear_combination Φ ξ' ω * P.like q i.val ξ' ω * P.gain i ξ' * q (P.site i) ω *
    sign_mul_self (ξ' i)

/-- The mean over the next report. -/
theorem Protocol.cond_report (hq : Regular q μ) (i : Fin K) {R : ℝ → Record K → ℝ}
    (hR : ∀ s, Known i.val (R s)) : P.cond q μ i.val (fun ξ _ => R (sign (ξ i)) ξ) ξ =
      ((1 + P.gain i ξ * P.signal q μ i ξ) * R 1 ξ +
        (1 - P.gain i ξ * P.signal q μ i ξ) * R (-1) ξ) / 2 := by
  have h1 : (fun (ξ : Record K) (_ : Ω) => R (sign (ξ i)) ξ) = fun ξ _ =>
      (R 1 ξ + R (-1) ξ) / 2 + sign (ξ i) * ((R 1 ξ - R (-1) ξ) / 2) := by
    funext ξ _
    rcases sign_eq (ξ i) with h | h <;> rw [h] <;> ring
  have hb := (hR 1).comp₂ (hR (-1)) fun a b => (a - b) / 2
  rw [h1, P.cond_add hq (fun _ => integrable_const _) (fun _ => integrable_const _),
    P.cond_record hq ((hR 1).comp₂ (hR (-1)) fun a b => (a + b) / 2),
    P.cond_sign hq i (fun _ => hb) (fun _ => integrable_const _), P.cond_mul hb]
  simp only [Protocol.signal]
  ring

/-- The decrease of a covariance under one report. -/
def Protocol.loss (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (F G : Ω → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ := P.gain i ξ ^ 2 *
  (P.cov q μ i.val F (q (P.site i)) ξ * P.cov q μ i.val G (q (P.site i)) ξ) /
    (1 - P.gain i ξ ^ 2 * P.signal q μ i ξ ^ 2)

theorem Protocol.cov_step (hq : Regular q μ) (i : Fin K) (hF : Integrable F μ)
    (hG : Integrable G μ) (hFG : Integrable (fun ω => F ω * G ω) μ) :
    P.cond q μ i.val (fun ξ _ => P.cov q μ (i.val+1) F G ξ) ξ =
      P.cov q μ i.val F G ξ - P.loss q μ F G i ξ := by
  let M (H : Ω → ℝ) (s : ℝ) (ξ : Record K) : ℝ := (P.cond q μ i.val (fun _ => H) ξ +
    P.gain i ξ * s * P.cond q μ i.val (fun _ ω => H ω * q (P.site i) ω) ξ) /
      (1 + P.gain i ξ * s * P.signal q μ i ξ)
  have hM (H : Ω → ℝ) (s : ℝ) : Known i.val (M H s) := fun ξ ξ' h => by
    simp only [M]
    rw [P.known_cond ξ ξ' h, P.known_cond ξ ξ' h, P.known_signal i ξ ξ' h, P.adapted i ξ ξ' h]
  have h1 {H : Ω → ℝ} (hH : Integrable H μ) (ξ : Record K) :
      P.cond q μ (i.val+1) (fun _ => H) ξ = M H (sign (ξ i)) ξ :=
    (eq_div_iff (P.factor_pos hq i ξ (ξ i)).ne').mpr (P.cond_next hq i hH)
  have h2 : (fun (ξ : Record K) (_ : Ω) => P.cov q μ (i.val+1) F G ξ) = fun ξ _ =>
      (fun s ξ => M (fun ω => F ω * G ω) s ξ - M F s ξ * M G s ξ) (sign (ξ i)) ξ := by
    funext ξ _
    rw [Protocol.cov, h1 hF, h1 hG, h1 hFG]
  have h0 := P.cond_report (ξ := ξ) hq i
    (R := fun s ξ => M (fun ω => F ω * G ω) s ξ - M F s ξ * M G s ξ)
    fun s ξ ξ' h => by simp only [hM _ s ξ ξ' h]
  rw [h2]
  refine h0.trans ?_
  have h3 := (P.factor_pos hq i ξ true).ne'
  have h4 := (P.factor_pos hq i ξ false).ne'
  simp only [sign, ite_true, Bool.false_eq_true, ite_false] at h3 h4
  have h5 : 1 - P.gain i ξ ^ 2 * P.signal q μ i ξ ^ 2 ≠ 0 := fun h =>
    mul_ne_zero h3 h4 (by linear_combination h)
  simp only [M, Protocol.loss, Protocol.cov]
  change _ = _ - P.gain i ξ ^ 2 * ((_ - _ * P.signal q μ i ξ) * (_ - _ * P.signal q μ i ξ)) / _
  generalize P.signal q μ i ξ = Q at *
  generalize P.gain i ξ = g at *
  have h6 : 1 + g * Q ≠ 0 := by simpa using h3
  have h7 : 1 - g * Q ≠ 0 := fun h => h4 (by linear_combination h)
  have h8 : 1 + g * -1 * Q = 1 - g * Q := by ring
  have h9 : 1 - g ^ 2 * Q ^ 2 = (1 + g * Q) * (1 - g * Q) := by ring
  rw [h8, h9, mul_one]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
