module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.FixedBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MeanReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Polynomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxApprox

/-! Uniform Cauchy estimates for centered box readings, continuity/marginal.md,
lines 45–59. Approximate the one-site test before varying either the
stationary Gibbs law or the centering constant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA
open scoped Topology

variable {N : ℕ+} {β : ℝ} {Q W : Spin N → ℝ}

theorem abs_meanError_sub_of_approx (hQ : Continuous Q) (hW : Continuous W)
    {δ : ℝ} (h : ∀ v, |Q v - W v| ≤ δ) (m : ℝ) (a : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    |meanError Q m a μ - meanError W m a μ| ≤ δ := by
  have hi {V : Spin N → ℝ} (hV : Continuous V) :
      Integrable (fun σ => |boxMean a V σ - m|) μ.toMeasure :=
    ((continuous_boxMean a hV).sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [meanError, meanError, ← integral_sub (hi hQ) (hi hW), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  refine ae_of_all _ fun σ => ?_
  rw [Real.norm_eq_abs]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact abs_boxMean_sub_le a h σ

theorem uniform_mean_cauchy (hβ : 0 < β) (hW : Continuous W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ r in atTop, ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant μ → IsGibbsState β μ → ∀ m : ℝ,
        |meanError W m a μ - meanError W m r μ| ≤ ε := by
  obtain ⟨P,hd,hP⟩ := PolynomialField.exists_approximation hβ hW (by positivity : 0 < ε / 4)
  obtain ⟨D,_,hD⟩ := exists_fixed_abs_bound P.continuous hd
  have ht : Tendsto (fun a => D * (isingDyadicSide a : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using Periodic.tendsto_inv_side.const_mul D
  have hsmall := ht.eventually_le_const (by positivity : 0 < (ε / 2)^2 / 2)
  filter_upwards [hsmall] with a ha
  filter_upwards [hsmall] with r hr μ hμ hg m
  have hpr : |meanError P m a μ - meanError P m r μ| ≤ ε / 2 := by
    refine (abs_meanError_sub_le P.continuous m a r μ).trans
      ((hD (Periodic.cube_card a) (Periodic.cube_card r) μ hμ hg).trans ?_)
    apply Real.sqrt_le_iff.mpr
    rw [mul_add]
    exact ⟨(half_pos hε).le, (add_le_add ha hr).trans_eq (add_halves _)⟩
  have he := abs_meanError_sub_of_approx P.continuous hW hP m
  refine (abs_sub_le _ (meanError P m a μ) _).trans ?_
  rw [abs_sub_comm _ (meanError P m a μ)]
  refine (add_le_add (he a μ) ((abs_sub_le _ (meanError P m r μ) _).trans
    (add_le_add hpr (he r μ)))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
