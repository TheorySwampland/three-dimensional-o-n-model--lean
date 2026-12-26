module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Density
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Each additional posterior copy contributes a subtraction of the relative
entropy of one observation. Data processing gives the required integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory InformationTheory Transport Heat

section Product

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {ρ μ : Measure E} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem product (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ)
    (ν : Measure F) [IsProbabilityMeasure ν] :
    ρ.prod ν ≪ μ.prod ν ∧ Integrable (llr (ρ.prod ν) (μ.prod ν)) (ρ.prod ν) := by
  have he : ρ.prod ν = (μ.prod ν).withDensity (fun u => ρ.rnDeriv μ u.1) := by
    rw [← prod_withDensity_left (Measure.measurable_rnDeriv ρ μ),
      Measure.withDensity_rnDeriv_eq _ _ h]
  have ha : ρ.prod ν ≪ μ.prod ν := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hr : (ρ.prod ν).rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun u => ρ.rnDeriv μ u.1 := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
  refine ⟨ha, (hi.comp_fst ν).congr ?_⟩
  filter_upwards [ha.ae_le hr] with u hu
  simp only [llr_def, hu]

end Product

variable {ι : Type} [Fintype ι] {ρ μ : Measure (ι → ℝ)}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] {σ : ℝ}
local notation "E" => (ι → ℝ)

/-- The logarithmic density ratio of the signal, at a fixed noise scale. -/
def readingRatio (ρ μ : Measure E) (σ : ℝ) (z : E) : ℝ :=
  Real.log (density ρ id σ z / density μ id σ z)

theorem ae_observed_density (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    volumeDensity (observed μ id σ) =ᵐ[volume] density μ id σ := by
  rw [observed_density μ measurable_id hσ]
  filter_upwards [Measure.rnDeriv_withDensity volume
    (continuous_density μ measurable_id σ).measurable.ennreal_ofReal] with z hz
  rw [volumeDensity, hz, ENNReal.toReal_ofReal (density_pos μ measurable_id hσ z).le]

theorem observation (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (hσ : 0 < σ) :
    Integrable (readingRatio ρ μ σ) (observed ρ id σ) ∧
      0 ≤ ∫ z, readingRatio ρ μ σ z ∂observed ρ id σ := by
  obtain ⟨ha, ht⟩ := product h hi (noise ι)
  have hp := probability_observed ρ measurable_id σ
  have hq := probability_observed μ measurable_id σ
  have hac : observed ρ id σ ≪ observed μ id σ := ha.map (measurable_read measurable_id σ)
  have hint : Integrable (llr (observed ρ id σ) (observed μ id σ)) (observed ρ id σ) :=
    integrable_llr_map ha (measurable_read measurable_id σ) ht
  have hv := observed_ac ρ measurable_id hσ
  have he : llr (observed ρ id σ) (observed μ id σ) =ᵐ[observed ρ id σ] readingRatio ρ μ σ := by
    filter_upwards [llr_eq_log_density hac (observed_ac μ measurable_id hσ),
      hv.ae_le (ae_observed_density ρ hσ), hv.ae_le (ae_observed_density μ hσ)] with z hz hr hm
    rw [hz, hr, hm, readingRatio]
  refine ⟨hint.congr he, ?_⟩
  rw [← integral_congr_ae he, ← toReal_klDiv_of_measure_eq hac (by simp)]
  exact ENNReal.toReal_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
