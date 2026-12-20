module

public import ONModel3D.StatisticalMechanics.Translation
public import MaximalCorrelation.Definition
import MaximalCorrelation.Bound
import MaximalCorrelation.Shift
import Mathlib.Tactic.Linarith

/-! The equal-radius version of the maximal correlation estimate at
every separation. As in OrderedPhase.CorrelationDecay, Cauchy–Schwarz
covers nearby centers. Translation preserves the full variance. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open QFTModel.ONModel3D.StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState covariance_sq_le maximal_correlation_bound_explicit var_shift)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]

theorem abs_window_covariance_le (hr : IsReflectionPositiveState μ) (x y : Site) (r : ℕ)
    {F H : SpinConfiguration N → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F H μ| ≤ 375 * (1 + (r : ℝ)) / (1 + dist x y) *
      Real.sqrt (variance F μ * variance H μ) := by
  have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  rcases le_total (4 * (1 + (r : ℝ))) (dist x y) with hd | hd
  · have h := maximal_correlation_bound_explicit (Spin N) μ hr x y r r
      (by simpa only [max_self] using hd) F H hF hH
    rw [Real.sqrt_mul_self (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h4 : 4 ≤ dist x y := by linarith only [hr₀, hd]
    rw [div_le_div_iff₀ (by linarith : 0 < dist x y) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1 + (r : ℝ))]
  · have h := covariance_sq_le hF.memLp hH.memLp
    have hc : |covariance F H μ| ≤ Real.sqrt (variance F μ * variance H μ) :=
      Real.le_sqrt_of_sq_le (by rwa [sq_abs])
    refine hc.trans ?_
    apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
    rw [one_le_div (by positivity)]
    linarith only [hr₀, hd]

theorem abs_shift_covariance_le (hr : IsReflectionPositiveState μ)
    {r : ℕ} {U : SpinConfiguration N → ℝ} (hU : IsLocalL2 μ (Metric.closedBall 0 r) U)
    (x y : Site) :
    |covariance (U ∘ shift x) (U ∘ shift y) μ| ≤
      375 * (1 + (r : ℝ)) / (1 + dist x y) * variance U μ := by
  have hl (a : Site) : IsLocalL2 μ (Metric.closedBall a r) (U ∘ shift a) := by
    simpa only [add_zero] using! hU.shift_ball hr a
  have hv (a : Site) : variance (U ∘ shift a) μ = variance U μ := var_shift hr a hU.memLp
  simpa only [hv, Real.sqrt_mul_self (variance_nonneg U μ)] using
    abs_window_covariance_le hr x y r (hl x) (hl y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
