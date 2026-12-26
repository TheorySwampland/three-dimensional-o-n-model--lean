module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Prediction
import Mathlib.Tactic.FunProp

/-! Least squares for the posterior mean under a Gaussian observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)

omit [Fintype ι] in
theorem integrable_coordinate_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (i : ι) :
    Integrable (fun ω => (v ω i)^2) μ := by
  have hi := integrable_coordinate μ hv hb i
  simp only [sq]
  exact hi.mul_bdd (c := L) hi.aestronglyMeasurable (ae_of_all _ fun _ => hb _ _)

omit [Fintype ι] in
theorem integrable_coordinate_sub_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (i : ι) (a : ℝ) :
    Integrable (fun ω => (v ω i - a)^2) μ := by
  have hi := (integrable_coordinate μ hv hb i).sub (integrable_const a)
  simp only [sq]
  exact hi.mul_bdd (c := L + |a|) hi.aestronglyMeasurable
    (ae_of_all _ fun ω => (norm_sub_le _ _).trans (add_le_add_left (hb ω i) _))

theorem squareError_mean_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (a : E) :
    (∫ ω, squareError (v ω) (fun i => ∫ x, v x i ∂μ) ∂μ) ≤
      ∫ ω, squareError (v ω) a ∂μ := by
  unfold squareError
  rw [integral_finsetSum _ (fun i _ => integrable_coordinate_sub_sq μ hv hb i _),
    integral_finsetSum _ (fun i _ => integrable_coordinate_sub_sq μ hv hb i _)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (integrable_coordinate μ hv hb i).aestronglyMeasurable
  rw [← variance_eq_integral hi.aemeasurable, ← variance_sub_const hi (a i)]
  exact variance_le_expectation_sq (hi.sub aestronglyMeasurable_const)

theorem predictionLoss_le (μ : Measure Ω) [IsProbabilityMeasure μ] {g : E → E}
    (hW : Measurable W) (hv : Measurable v) (hg : Measurable g)
    (hb : ∀ ω i, |v ω i| ≤ L) (hk : ∀ z i, |g z i| ≤ L) (hσ : 0 < σ) :
    predictionLoss μ W v σ ≤ ∫ u, squareError (v u.1) (g (read W σ u)) ∂μ.prod (noise ι) := by
  have hm := (continuous_forecast μ hW hv hb hσ).measurable
  have h1 := integrable_integral_post hW hσ (measurable_squareError hv hm)
    (integrable_squareError μ hW hv hm hb (forecast_bound μ hW hb hσ) σ)
  have h2 := integrable_integral_post hW hσ (measurable_squareError hv hg)
    (integrable_squareError μ hW hv hg hb hk σ)
  rw [predictionLoss_eq_post μ hW hv hb hσ,
    integral_read_eq_integral_post hW hσ (measurable_squareError hv hg)
      (integrable_squareError μ hW hv hg hb hk σ)]
  refine integral_mono h1 h2 fun z => ?_
  have := probability_post μ hW hσ z
  exact squareError_mean_le (post μ W σ z) hv hb (g z)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
