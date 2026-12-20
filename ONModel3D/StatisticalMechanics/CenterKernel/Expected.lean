module

public import ONModel3D.StatisticalMechanics.CenterKernel.Gap
public import ONModel3D.StatisticalMechanics.CenterKernel.PairCost
public import ONModel3D.StatisticalMechanics.CenterKernel.Truncate
public import ONModel3D.StatisticalMechanics.CenterKernel.Exchange

/-! Integrate the truncated prediction loss under any coupling of the
two strip marginals, center-kernel/latent.md, lines 48–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {D S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Plan.loss (hπ : Plan S μ ν π) (ω : SpinConfiguration N)
    {r : SpinConfiguration N → ℝ} (hr : Posterior D μ ν r) (hd : DependsOn r (S : Set Site))
    (R : Predictor E) {H : SpinConfiguration N → E} (hH : Continuous H)
    (hh : DependsOn H (S : Set Site)) {T : ℝ} (ht : 0 < T) :
    score μ ν r ^ 2 ≤
      (∫ z, ‖H (fillRegion S ω z.1) - H (fillRegion S ω z.2)‖^2 ∂π.toMeasure) / T +
        2 * Real.exp T * ∫ σ, R.error (H σ) (r σ) ∂mass μ ν := by
  let F (σ : SpinConfiguration N) := R.error (H σ) (r σ)
  have hf : Measurable F := R.measurable_error hH hr.continuous
  have hdep : DependsOn F (S : Set Site) := by
    intro σ τ he
    unfold F
    rw [hh he, hd he]
  have hb (σ) : |F σ| ≤ 4 := by
    unfold F
    rw [abs_of_nonneg (R.nonneg (H σ) (r σ))]
    exact R.error_le _ (hr.bound σ)
  have hc := hH.comp (continuous_fill S ω)
  have hi : Integrable (fun z => ‖H (fillRegion S ω z.1) - H (fillRegion S ω z.2)‖^2 / T)
      π.toMeasure :=
    Continuous.integrable_of_hasCompactSupport
      ((((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm.pow 2).div_const T)
      (.of_compactSpace _)
  have hj := (integrable_pair π ω hf hb).const_mul (2 * Real.exp T)
  refine (hπ.gap ω hr hd).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) (hi.add hj) ?_).trans_eq ?_)
  · exact ae_of_all _ fun z => R.cutoff _ _ (hr.bound _) (hr.bound _) ht
  · rw [MeasureTheory.integral_add' hi hj, integral_div, integral_const_mul,
      hπ.integral_add ω hf hdep hb]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
