module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Channel
import Mathlib.Tactic.FieldSimp

/-! Changing the prior multiplies all the individual data likelihoods and divides
by the observation likelihoods for the additional posterior draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Replica Linear Heat
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ}

local notation "E" => (ι → ℝ)

/-- The product of the likelihood ratios of the individual tables. -/
def priorRatio (ρ μ : Measure E) (κ : Type) [Fintype κ] (x : Stack κ ι) : ℝ≥0∞ :=
  ∏ a, ρ.rnDeriv μ (replica x a)

/-- Product of the changes to the posterior normalizers. -/
def normalizer (ρ μ : Measure E) (b : κ → Bool) (σ : ℝ) (A : Signal ι) : ℝ :=
  ∏ k, density μ id (scale b σ (some k)) (reading b A (some k)) /
    density ρ id (scale b σ (some k)) (reading b A (some k))

/-- Likelihood ratio of the full experiment. -/
def ratio (ρ μ : Measure E) (b : κ → Bool) (σ : ℝ) (u : Sample κ ι) : ℝ≥0∞ :=
  priorRatio ρ μ κ u.1 * ENNReal.ofReal (normalizer ρ μ b σ u.2)

omit [Fintype ι] in
theorem measurable_priorRatio (ρ μ : Measure E) (κ : Type) [Fintype κ] :
    Measurable (priorRatio ρ μ κ) :=
  Finset.measurable_fun_prod _ fun a _ =>
    (Measure.measurable_rnDeriv ρ μ).comp (measurable_replica a)



theorem normalizer_pos (ρ μ : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) : 0 < normalizer ρ μ b σ A :=
  Finset.prod_pos fun k _ => div_pos (density_pos μ measurable_id (scale_pos b hσ (some k)) _)
    (density_pos ρ measurable_id (scale_pos b hσ (some k)) _)

theorem measurable_normalizer (ρ μ : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (b : κ → Bool) (σ : ℝ) : Measurable (normalizer ρ μ b σ) := by
  unfold normalizer
  refine Finset.measurable_fun_prod _ fun k _ => ?_
  exact ((continuous_density μ measurable_id _).comp (continuous_reading b (some k))).measurable.div
    ((continuous_density ρ measurable_id _).comp (continuous_reading b (some k))).measurable

theorem measurable_ratio (ρ μ : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (b : κ → Bool) (σ : ℝ) : Measurable (ratio ρ μ b σ) :=
  ((measurable_priorRatio ρ μ κ).comp measurable_fst).mul
    (((measurable_normalizer ρ μ b σ).comp measurable_snd).ennreal_ofReal)

theorem likelihood_change (ρ μ : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (x : Stack κ ι) (A : Signal ι) :
    likelihood ρ b σ x A = likelihood μ b σ x A * normalizer ρ μ b σ A := by
  unfold likelihood normalizer
  conv_rhs => rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp := density_pos μ measurable_id (scale_pos b hσ (some k)) (reading b A (some k))
  have hq := density_pos ρ measurable_id (scale_pos b hσ (some k)) (reading b A (some k))
  unfold factor
  field_simp

theorem log_normalizer (ρ μ : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) :
    Real.log (normalizer ρ μ b σ A) =
      -∑ k, readingRatio ρ μ (scale b σ (some k)) (reading b A (some k)) := by
  unfold normalizer
  rw [Real.log_prod, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [readingRatio, ← Real.log_inv, inv_div]
  · exact fun k _ => (div_pos (density_pos μ measurable_id (scale_pos b hσ (some k)) _)
      (density_pos ρ measurable_id (scale_pos b hσ (some k)) _)).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
