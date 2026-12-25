module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The sine of a bounded observable against another one, from the bounds of the odd powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open MeasureTheory

theorem sine_le {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {Ψ : Ω → ℂ}
    (hX : Continuous X) (hΨ : Continuous Ψ) (hi : ∀ k : ℕ, Integrable (fun ω => X ω ^ k * (Ψ ω).re) μ)
    {s d : ℝ} (hs : 0 ≤ s) (hd : ∀ n : ℕ, s ^ (2 * n + 1) / (2 * n + 1).factorial *
      ‖∫ ω, (X ω : ℂ) ^ (2 * n + 1) * Ψ ω ∂μ‖ ≤ d * (1 / 4) ^ n) :
    |∫ ω, Real.sin (s * X ω) * (Ψ ω).re ∂μ| ≤ 4 / 3 * d := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  have hC' (ω : Ω) : |X ω| ≤ |C| := (hC ω (Set.mem_univ _)).trans (le_abs_self C)
  have hD' (ω : Ω) : |(Ψ ω).re| ≤ |D| :=
    (Complex.abs_re_le_norm _).trans ((hD ω (Set.mem_univ _)).trans (le_abs_self D))
  let F (n : ℕ) (ω : Ω) : ℝ := (-1) ^ n * (s ^ (2 * n + 1) / (2 * n + 1).factorial) *
    (X ω ^ (2 * n + 1) * (Ψ ω).re)
  have hF (n : ℕ) : Integrable (F n) μ := (hi (2 * n + 1)).const_mul _
  have hsum : Summable fun n : ℕ => (s * |C|) ^ (2 * n + 1) / (2 * n + 1).factorial * |D| := by
    refine Summable.mul_right _ ?_
    exact (Real.summable_pow_div_factorial (s * |C|)).comp_injective
      (i := fun n : ℕ => 2 * n + 1) fun a b h => by simpa using h
  have hbound (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ (s * |C|) ^ (2 * n + 1) / (2 * n + 1).factorial * |D| := by
    have h1 : ‖F n ω‖ = s ^ (2 * n + 1) / (2 * n + 1).factorial *
        (|X ω| ^ (2 * n + 1) * |(Ψ ω).re|) := by
      simp only [F]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_pow]
    rw [h1]
    calc _ ≤ s ^ (2 * n + 1) / (2 * n + 1).factorial * (|C| ^ (2 * n + 1) * |D|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC' ω) _) (hD' ω) (abs_nonneg _)
            (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hs1 : HasSum (fun n => ∫ ω, F n ω ∂μ) (∫ ω, ∑' n, F n ω ∂μ) := by
    refine hasSum_integral_of_summable_integral_norm hF (Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) hsum)
    calc ∫ ω, ‖F n ω‖ ∂μ ≤ ∫ _ω, (s * |C|) ^ (2 * n + 1) / (2 * n + 1).factorial * |D| ∂μ :=
          integral_mono (hF n).norm (integrable_const _) (hbound n)
      _ = _ := by simp
  have he (ω : Ω) : ∑' n, F n ω = Real.sin (s * X ω) * (Ψ ω).re := by
    refine (((Real.hasSum_sin (s * X ω)).mul_right (Ψ ω).re).congr_fun fun n => ?_).tsum_eq
    simp only [F]
    rw [mul_pow]; ring
  simp only [he] at hs1
  have hterm (n : ℕ) : ‖∫ ω, F n ω ∂μ‖ ≤ d * (1 / 4) ^ n := by
    refine le_trans ?_ (hd n)
    have e1 : ∫ ω, X ω ^ (2 * n + 1) * (Ψ ω).re ∂μ =
        (∫ ω, (X ω : ℂ) ^ (2 * n + 1) * Ψ ω ∂μ).re := by
      by_cases hc : Integrable (fun ω => (X ω : ℂ) ^ (2 * n + 1) * Ψ ω) μ
      · refine Eq.trans ?_ (integral_re hc)
        refine integral_congr_ae (.of_forall fun ω => ?_)
        simp only [RCLike.re_to_complex]
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      · exact absurd (((Complex.continuous_ofReal.comp hX).pow _).mul hΨ |>.integrable_of_hasCompactSupport
          (.of_compactSpace _)) hc
    simp only [F]
    rw [integral_const_mul, e1, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  have hg : HasSum (fun n : ℕ => d * (1 / 4 : ℝ) ^ n) (d * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left d
  rw [← Real.norm_eq_abs, ← hs1.tsum_eq]
  refine (tsum_of_norm_bounded hg hterm).trans (le_of_eq (by norm_num; ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
