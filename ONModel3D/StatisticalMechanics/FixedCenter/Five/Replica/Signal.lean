module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Stack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The signal consists of a fine Gaussian reading and an independent Gaussian
increment. Conditioning on this pair puts the original replica at the fine
posterior and the remaining replicas at their assigned posteriors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

theorem signal_eq_map (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    signal μ σ = ((observed μ id σ).prod (noise ι)).map
      (fun u => (u.1, read id (Real.sqrt 3 * σ) u)) := by
  have hm := (continuous_density μ measurable_id σ).measurable
  have hq := measurable_pdf (ι := ι) measurable_id (Real.sqrt 3 * σ)
  erw [joint_density _ measurable_id (by positivity : 0 < Real.sqrt 3 * σ),
    observed_density μ measurable_id hσ, prod_withDensity_left hm.ennreal_ofReal,
    ← withDensity_mul _ (hm.ennreal_ofReal.comp measurable_fst) hq.ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun A => ?_)
  exact ENNReal.ofReal_mul (density_pos μ measurable_id hσ A.1).le

theorem probability_signal (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    IsProbabilityMeasure (signal μ σ) := by
  have := probability_observed μ measurable_id σ
  rw [signal_eq_map μ hσ]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_read measurable_id _)).aemeasurable).mpr inferInstance

theorem signal_map_fst (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    (signal μ σ).map Prod.fst = observed μ id σ := by
  rw [signal_eq_map μ hσ, Measure.map_map measurable_fst
    (measurable_fst.prodMk (measurable_read measurable_id _))]
  exact (measurePreserving_fst (ν := noise ι)).map_eq

theorem likelihood_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (x : Stack κ ι) (A : Signal ι) :
    likelihood μ b σ x A =
      (density μ id σ A.1 * Heat.pdf (Real.sqrt 3 * σ) A.1 A.2) * stackFactor μ b σ A x := by
  have hd := density_pos μ measurable_id hσ A.1
  rw [likelihood, stackFactor, Fintype.prod_option, ← mul_assoc]
  congr 1
  rw [factor, reading_none, scale_none]
  field_simp

theorem law_eq_stackFactor (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    law μ b σ = ((stackPrior μ κ).prod (signal μ σ)).withDensity
      (fun u => ENNReal.ofReal (stackFactor μ b σ u.2 u.1)) := by
  have h1 : Measurable fun A : Signal ι =>
      density μ id σ A.1 * Heat.pdf (Real.sqrt 3 * σ) A.1 A.2 :=
    ((continuous_density μ measurable_id σ).measurable.comp measurable_fst).mul
      (continuous_pdf (Real.sqrt 3 * σ)).measurable
  have h2 := (continuous_stackFactor μ b hσ).measurable
  erw [signal, prod_withDensity_right h1.ennreal_ofReal,
    ← withDensity_mul _ (h1.ennreal_ofReal.comp measurable_snd) h2.ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun u => ?_)
  change ENNReal.ofReal (likelihood μ b σ u.1 u.2) = _
  rw [likelihood_eq μ b hσ]
  exact ENNReal.ofReal_mul' (stackFactor_pos μ b hσ _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
