module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral

/-! The drift of the reports of a protocol caused by keeping an event of the whole
record, integrated over the configuration.
The entropy part of non-gaussianity/positive/change.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {G : Record K → Ω → ℝ}

/-- The change of the mean of report `i`, for a fixed configuration, when `G` is kept. -/
def Protocol.keepDrift (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ) (i : Fin K)
    (ξ : Record K) (ω : Ω) : ℝ :=
  (∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω * sign (ξ' i)) /
    (∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω) - P.gain i ξ * q (P.site i) ω

omit [MeasurableSpace Ω] in
/-- The total mass of the likelihood, for every configuration. -/
theorem Protocol.sum_like_top (P : Protocol V K) (q : V → Ω → ℝ) (ω : Ω) :
    ∑ ξ, P.like q K ξ ω = 2 ^ K := by
  have h := P.sum_like (q := q) le_rfl K.zero_le le_rfl (known_const (1 : ℝ))
    (fun _ => true) ω
  simpa [block_zero, P.like_zero] using h

/-- The mean of a report given the earlier ones, for a fixed configuration. -/
theorem Protocol.like_drift (hq : Regular q μ) (i : Fin K) (ξ : Record K) (ω : Ω) :
    (∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * sign (ξ' i)) /
      ∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω = P.gain i ξ * q (P.site i) ω := by
  have h1 := P.sum_like (q := q) le_rfl i.isLt.le le_rfl (known_const (1 : ℝ)) ξ ω
  have h2 := P.sum_like (q := q) i.val.le_succ i.isLt le_rfl
    (known_sign (K := K) i.val.lt_succ_self) ξ ω
  simp only [one_mul] at h1
  have h3 (η : Record K) : sign (η i) * P.like q (i.val + 1) η ω =
      P.like q i.val η ω * sign (η i) +
        P.like q i.val η ω * (P.gain i η * q (P.site i) ω) := by
    rw [P.like_succ]
    linear_combination P.like q i.val η ω * P.gain i η * q (P.site i) ω * sign_mul_self (η i)
  have h4 : 0 < ∑ ξ' ∈ block i.val ξ, P.like q i.val ξ' ω :=
    Finset.sum_pos (fun ξ' _ => P.like_pos hq _ ξ' ω) ⟨_, self_mem_block⟩
  simp only [mul_comm (sign _) (P.like q K _ ω)] at h2
  rw [h2, h1]
  simp only [h3]
  rw [Finset.sum_add_distrib, sum_sign le_rfl (P.known_like ω), zero_add,
    sum_block_known ((P.adapted i).comp (· * q (P.site i) ω)), mul_div_cancel_left₀ _ h4.ne']

theorem Protocol.keepDrift_eq (hq : Regular q μ) (i : Fin K) (ξ : Record K) (ω : Ω) :
    P.keepDrift q G i ξ ω = drift (fun ξ => P.like q K ξ ω) (fun ξ => G ξ ω) i ξ := by
  rw [Protocol.keepDrift, drift, P.like_drift hq]

theorem Protocol.keepDrift_bound (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω) (i : Fin K)
    (ξ : Record K) (ω : Ω) : |P.keepDrift q G i ξ ω| ≤ 2 := by
  have h1 (ξ' : Record K) : 0 ≤ P.like q K ξ' ω * G ξ' ω :=
    mul_nonneg (P.like_pos hq K ξ' ω).le (hG ξ' ω)
  have h2 : |(∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω * sign (ξ' i)) /
      ∑ ξ' ∈ block i.val ξ, P.like q K ξ' ω * G ξ' ω| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Finset.sum_nonneg fun ξ' _ => h1 ξ')]
    refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
      (Finset.sum_nonneg fun ξ' _ => h1 ξ')
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rcases sign_eq (ξ' i) with h | h <;> simp [h, abs_of_nonneg (h1 ξ')]
  have h3 : |P.gain i ξ * q (P.site i) ω| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (P.nonneg i ξ)]
    nlinarith [P.nonneg i ξ, P.le_half i ξ, hq.bound (P.site i) ω, abs_nonneg (q (P.site i) ω)]
  exact (abs_sub _ _).trans (by linarith)

theorem Protocol.keepDrift_measurable (hq : Regular q μ)
    (hm : ∀ ξ, AEStronglyMeasurable (G ξ) μ) (i : Fin K) (ξ : Record K) :
    AEStronglyMeasurable (P.keepDrift q G i ξ) μ := by
  have h1 (ξ' : Record K) : AEStronglyMeasurable (fun ω => P.like q K ξ' ω * G ξ' ω) μ :=
    (P.like_measurable hq K ξ').mul (hm ξ')
  refine AEStronglyMeasurable.sub (AEMeasurable.aestronglyMeasurable (AEMeasurable.div ?_ ?_))
    ((hq.measurable _).const_mul _)
  · exact (Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ => (h1 ξ').mul_const _).aemeasurable
  · exact (Finset.aestronglyMeasurable_fun_sum _ fun ξ' _ => h1 ξ').aemeasurable

/-- The drift for a fixed configuration, with the normalized mass of the kept event. -/
theorem Protocol.sum_keepDrift (hq : Regular q μ) (hG : ∀ ξ ω, 0 ≤ G ξ ω)
    (hG' : ∀ ξ ω, G ξ ω ≤ 1) (ω : Ω) :
    (∑ i, ∑ ξ, G ξ ω * P.keepDrift q G i ξ ω ^ 2 * P.like q K ξ ω) / 2 ^ K ≤
      2 * Real.negMulLog ((∑ ξ, G ξ ω * P.like q K ξ ω) / 2 ^ K) := by
  have h1 := sum_drift (fun ξ => P.like_pos hq K ξ ω) (fun ξ => hG ξ ω) fun ξ => hG' ξ ω
  rw [P.sum_like_top] at h1
  have h2 : ∑ i, ∑ ξ, G ξ ω * P.keepDrift q G i ξ ω ^ 2 * P.like q K ξ ω =
      ∑ ξ, P.like q K ξ ω * G ξ ω *
        ∑ i, drift (fun ξ => P.like q K ξ ω) (fun ξ => G ξ ω) i ξ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.keepDrift_eq hq]
    ring
  rw [h2, div_le_iff₀ (by positivity)]
  refine h1.trans_eq ?_
  simp only [mul_comm (G _ ω)]
  rw [Real.negMulLog, ← inv_div (2 ^ K : ℝ), Real.log_inv, inv_div]
  field_simp

variable [IsProbabilityMeasure μ]

/-- The integrated drift is bounded by the entropy of the kept event. -/
theorem Protocol.keep_drift (hq : Regular q μ) (hm : ∀ ξ, AEStronglyMeasurable (G ξ) μ)
    (hG : ∀ ξ ω, 0 ≤ G ξ ω) (hG' : ∀ ξ ω, G ξ ω ≤ 1) :
    ∑ i, P.total q μ (fun ξ ω => G ξ ω * P.keepDrift q G i ξ ω ^ 2) ≤
      2 * P.total q μ G * Real.log (1 / P.total q μ G) := by
  have h1 (ξ : Record K) : Integrable (fun ω => G ξ ω * P.like q K ξ ω) μ :=
    P.integrable_mul hq K ξ (Integrable.of_bound (hm ξ) 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hG ξ ω)]
      exact hG' ξ ω))
  have h2 (i : Fin K) (ξ : Record K) :
      Integrable (fun ω => G ξ ω * P.keepDrift q G i ξ ω ^ 2 * P.like q K ξ ω) μ := by
    refine P.integrable_mul hq K ξ (Integrable.of_bound
      ((hm ξ).mul ((P.keepDrift_measurable hq hm i ξ).pow 2)) 4 (ae_of_all _ fun ω => ?_))
    have h3 := sq_le_sq' (abs_le.mp (P.keepDrift_bound hq hG i ξ ω)).1
      (abs_le.mp (P.keepDrift_bound hq hG i ξ ω)).2
    rw [Real.norm_of_nonneg (mul_nonneg (hG ξ ω) (sq_nonneg _))]
    nlinarith [hG ξ ω, hG' ξ ω, sq_nonneg (P.keepDrift q G i ξ ω)]
  let g (ω : Ω) : ℝ := (∑ ξ, G ξ ω * P.like q K ξ ω) / 2 ^ K
  have h3 : Integrable g μ := (integrable_finsetSum _ fun ξ _ => h1 ξ).div_const _
  have h4 (ω : Ω) : 0 ≤ g ω := div_nonneg (Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (hG ξ ω) (P.like_pos hq K ξ ω).le) (by positivity)
  have h5 (ω : Ω) : g ω ≤ 1 := by
    rw [div_le_one (by positivity), ← P.sum_like_top q ω]
    exact Finset.sum_le_sum fun ξ _ => mul_le_of_le_one_left (P.like_pos hq K ξ ω).le (hG' ξ ω)
  have h6 : Integrable (Real.negMulLog ∘ g) μ := by
    refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
      h3.aestronglyMeasurable) 1 (ae_of_all _ fun ω => ?_)
    rw [Function.comp, Real.norm_of_nonneg (Real.negMulLog_nonneg (h4 ω) (h5 ω))]
    rcases eq_or_ne (g ω) 1 with h | h
    · simp [h]
    · linarith [Real.negMulLog_lt_one_sub_self (h4 ω) h, h4 ω]
  have h7 : ∫ ω, g ω ∂μ = P.total q μ G := by
    rw [integral_div, integral_finsetSum _ fun ξ _ => h1 ξ]
    rfl
  have h8 := Real.concaveOn_negMulLog.le_map_integral Real.continuous_negMulLog.continuousOn
    isClosed_Ici (ae_of_all _ h4) h3 h6
  rw [h7] at h8
  have h9 : ∑ i, P.total q μ (fun ξ ω => G ξ ω * P.keepDrift q G i ξ ω ^ 2) =
      ∫ ω, (∑ i, ∑ ξ, G ξ ω * P.keepDrift q G i ξ ω ^ 2 * P.like q K ξ ω) / 2 ^ K ∂μ := by
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun ξ _ => h2 i ξ,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun ξ _ => h2 i ξ]
    rfl
  rw [h9]
  calc _ ≤ ∫ ω, 2 * Real.negMulLog (g ω) ∂μ := integral_mono
        ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun ξ _ => h2 i ξ).div_const _)
        (h6.const_mul 2) fun ω => P.sum_keepDrift hq hG hG' ω
    _ = 2 * ∫ ω, Real.negMulLog (g ω) ∂μ := integral_const_mul _ _
    _ ≤ 2 * Real.negMulLog (P.total q μ G) := by gcongr
    _ = _ := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
