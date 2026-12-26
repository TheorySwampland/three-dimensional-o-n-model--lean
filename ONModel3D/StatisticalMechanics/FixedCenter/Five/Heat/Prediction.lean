module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Loss
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FunProp

/-! Posterior squared prediction loss for a bounded vector observable. This applies
both to the original cost gradient and to the velocity after the coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)

/-- Prediction of a vector observable after a Gaussian reading. -/
def forecast (μ : Measure Ω) (W v : Ω → E) (σ : ℝ) (z : E) : E :=
  fun i => ∫ ω, v ω i ∂post μ W σ z

/-- Squared coordinate error summed over the table. -/
def squareError (v w : E) : ℝ := ∑ i, (v i - w i)^2

/-- Mean squared error for a table-valued observable, given a noisy signal. -/
def predictionLoss (μ : Measure Ω) (W v : Ω → E) (σ : ℝ) : ℝ :=
  ∫ u, squareError (v u.1) (forecast μ W v σ (read W σ u)) ∂μ.prod (noise ι)

theorem continuous_squareError :
    Continuous (fun z : E × E => squareError z.1 z.2) := by
  unfold squareError
  fun_prop

theorem norm_squareError_le {x y : E} (hx : ∀ i, |x i| ≤ L) (hy : ∀ i, |y i| ≤ L) :
    ‖squareError x y‖ ≤ ∑ _i : ι, (L + L)^2 := by
  rw [squareError, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (hx i) (hy i))) _

omit [Fintype ι] in
theorem integrable_coordinate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (i : ι) :
    Integrable (fun ω => v ω i) μ :=
  Integrable.of_bound ((measurable_pi_apply i).comp hv).aestronglyMeasurable L
    (ae_of_all _ fun _ => hb _ _)

theorem forecast_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (hb : ∀ ω i, |v ω i| ≤ L) (hσ : 0 < σ) (z : E) (i : ι) :
    |forecast μ W v σ z i| ≤ L := by
  have := probability_post μ hW hσ z
  have h := norm_integral_le_of_norm_le_const (μ := post μ W σ z)
    (f := fun ω => v ω i) (C := L) (ae_of_all _ fun _ => hb _ _)
  simpa only [forecast, Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem continuous_forecast (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (hσ : 0 < σ) :
    Continuous (forecast μ W v σ) :=
  continuous_pi fun i => continuous_post_mean (A := fun _ : E => W)
    (fun _ => hW) (fun _ => continuous_const) continuous_id hσ (integrable_coordinate μ hv hb i)

theorem predictionLoss_nonneg (μ : Measure Ω) (W v : Ω → E) (σ : ℝ) :
    0 ≤ predictionLoss μ W v σ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem loss_as_prediction (π : Measure (E × E)) (c : ℝ → ℝ) (σ s : ℝ) :
    loss π c σ s = predictionLoss π (Transport.point s) (Transport.speed c) σ := rfl

theorem measurable_squareError {g : E → E} (hv : Measurable v) (hg : Measurable g) :
    Measurable (fun u : Ω × E => squareError (v u.1) (g u.2)) := by
  have h := (continuous_squareError (ι := ι)).measurable.comp
    ((hv.comp (measurable_fst (β := E))).prodMk (hg.comp measurable_snd))
  exact h

theorem integrable_squareError (μ : Measure Ω) [IsProbabilityMeasure μ] {g : E → E}
    (hW : Measurable W) (hv : Measurable v) (hg : Measurable g)
    (hb : ∀ ω i, |v ω i| ≤ L) (hk : ∀ z i, |g z i| ≤ L) (σ : ℝ) :
    Integrable (fun u => squareError (v u.1) (g (read W σ u))) (μ.prod (noise ι)) := by
  have h := (measurable_squareError hv hg).comp (measurable_fst.prodMk (measurable_read hW σ))
  exact Integrable.of_bound h.aestronglyMeasurable (∑ _i : ι, (L + L)^2)
    (ae_of_all _ fun u => norm_squareError_le (hb u.1) (hk (read W σ u)))

theorem predictionLoss_eq_post (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) (hσ : 0 < σ) :
    predictionLoss μ W v σ = ∫ z,
      ∫ ω, squareError (v ω) (forecast μ W v σ z) ∂post μ W σ z ∂observed μ W σ := by
  have hm := (continuous_forecast μ hW hv hb hσ).measurable
  exact integral_read_eq_integral_post hW hσ (measurable_squareError hv hm)
    (integrable_squareError μ hW hv hm hb (forecast_bound μ hW hb hσ) σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
