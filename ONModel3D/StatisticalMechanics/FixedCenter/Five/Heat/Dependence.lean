module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Prediction
import Mathlib.Tactic.FunProp

/-! Continuity of prediction loss when both the signal and the bounded observable
vary along a path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {A B : X → Ω → ι → ℝ} {Z : X → ι → ℝ}

theorem continuous_forecast_param (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (ca : ∀ ω, Continuous fun t => A t ω) (cb : ∀ ω, Continuous fun t => B t ω)
    (hL : ∀ t ω i, |B t ω i| ≤ L) (hσ : 0 < σ) (hZ : Continuous Z) :
    Continuous fun t => forecast μ (A t) (B t) σ (Z t) := by
  have hd : Continuous fun t => density μ (A t) σ (Z t) := by
    simpa only [one_mul, density] using continuous_weighted hA ca hZ σ
      (integrable_const (μ := μ) (1 : ℝ))
  refine continuous_pi fun i => ?_
  simp only [forecast, integral_post μ (hA _) hσ]
  refine Continuous.div ?_ hd fun t => (density_pos μ (hA t) hσ _).ne'
  refine continuous_of_dominated
    (fun t => (integrable_coordinate μ (hB t) (hL t) i).aestronglyMeasurable.mul
      (measurable_pdf_left (hA t) σ (Z t)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun ω => ?_)
    (integrable_const (L * pdf σ (0 : ι → ℝ) 0)) (ae_of_all _ fun ω => ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pdf_nonneg _ _ _)]
    exact mul_le_mul (hL t ω i) (pdf_le _ _ _) (pdf_nonneg _ _ _)
      ((abs_nonneg _).trans (hL t ω i))
  · have hc := (continuous_pdf (ι := ι) σ).comp ((ca ω).prodMk hZ)
    exact ((continuous_apply i).comp (cb ω)).mul hc

theorem continuous_predictionLoss (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (ca : ∀ ω, Continuous fun t => A t ω) (cb : ∀ ω, Continuous fun t => B t ω)
    (hL : ∀ t ω i, |B t ω i| ≤ L) (hσ : 0 < σ) :
    Continuous fun t => predictionLoss μ (A t) (B t) σ := by
  refine continuous_of_dominated (μ := μ.prod (noise ι))
    (F := fun t (u : Ω × E) => squareError (B t u.1)
      (forecast μ (A t) (B t) σ (read (A t) σ u)))
    (fun t => (integrable_squareError μ (hA t) (hB t)
      (continuous_forecast μ (hA t) (hB t) (hL t) hσ).measurable
      (hL t) (forecast_bound μ (hA t) (hL t) hσ) σ).aestronglyMeasurable)
    (fun t => ae_of_all _ fun u => norm_squareError_le (hL t u.1)
      (forecast_bound μ (hA t) (hL t) hσ (read (A t) σ u)))
    (integrable_const (∑ _i : ι, (L + L)^2)) (ae_of_all _ fun u => ?_)
  have hZ : Continuous fun t => read (A t) σ u :=
    (ca u.1).add (continuous_const (y := σ • u.2))
  have hf := continuous_forecast_param μ hA hB ca cb hL hσ hZ
  have h := (continuous_squareError (ι := ι)).comp ((cb u.1).prodMk hf)
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
