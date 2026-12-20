module

public import ONModel3D.StatisticalMechanics.CenterKernel.Prediction
import Mathlib.MeasureTheory.Integral.Prod

/-! Exchange the configuration and Gaussian integrals of a bounded
prediction error, center-kernel/latent.md, lines 11–54. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Predictor

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ+}
    {H : SpinConfiguration N → E} {r : SpinConfiguration N → ℝ}

private theorem continuous_weighted_error (R : Predictor E) (hH : Continuous H) (hr : Continuous r) :
    Continuous (fun p : SpinConfiguration N × E =>
      (R.value p.2 - r p.1)^2 * kernel (H p.1) p.2) := by
  have hv := R.continuous
  unfold kernel
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_error (R : Predictor E) (hH : Continuous H) (hr : Continuous r) :
    Measurable (fun σ => R.error (H σ) (r σ)) :=
  ((R.continuous_weighted_error hH hr).stronglyMeasurable.integral_prod_right'
    (ν := stdGaussian E)).measurable

private theorem integrable_weighted_error (R : Predictor E) (p : Measure (SpinConfiguration N))
    [IsFiniteMeasure p] (hH : Continuous H) (hr : Continuous r) (hb : ∀ σ, |r σ| ≤ 1) :
    Integrable (fun q : SpinConfiguration N × E =>
      (R.value q.2 - r q.1)^2 * kernel (H q.1) q.2) (p.prod (stdGaussian E)) := by
  refine (integrable_prod_iff (R.continuous_weighted_error hH hr).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun σ => R.integrable (H σ) (r σ), ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le)]
  refine (integrable_const (4 : ℝ)).mono' (R.measurable_error hH hr).aestronglyMeasurable ?_
  filter_upwards with σ
  change ‖R.error (H σ) (r σ)‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (R.nonneg _ _)]
  exact R.error_le _ (hb σ)

theorem exchange (R : Predictor E) (p : Measure (SpinConfiguration N)) [IsFiniteMeasure p]
    (hH : Continuous H) (hr : Continuous r) (hb : ∀ σ, |r σ| ≤ 1) :
    (∫ σ, R.error (H σ) (r σ) ∂p) =
      ∫ z, ∫ σ, (R.value z - r σ)^2 * kernel (H σ) z ∂p ∂stdGaussian E :=
  integral_integral_swap (f := fun σ z => (R.value z - r σ)^2 * kernel (H σ) z)
    (R.integrable_weighted_error p hH hr hb)

theorem integrable_reverse (R : Predictor E) (p : Measure (SpinConfiguration N))
    [IsFiniteMeasure p] (hH : Continuous H) (hr : Continuous r) (hb : ∀ σ, |r σ| ≤ 1) :
    Integrable (fun z => ∫ σ, (R.value z - r σ)^2 * kernel (H σ) z ∂p) (stdGaussian E) :=
  (R.integrable_weighted_error p hH hr hb).integral_prod_right

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Predictor
