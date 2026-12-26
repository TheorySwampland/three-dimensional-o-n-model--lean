module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Prediction
import Mathlib.Tactic.FunProp

/-! Transferring the prediction problem between a hidden law and its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)

variable {g : (ι → ℝ) → ι → ℝ}

omit [IsProbabilityMeasure μ] in
theorem density_map (μ : Measure Ω) (hW : Measurable W) (σ : ℝ) (z : E) :
    density (μ.map W) id σ z = density μ W σ z := by
  unfold density
  rw [integral_map hW.aemeasurable (measurable_pdf_left measurable_id σ z).aestronglyMeasurable]
  rfl

omit [IsProbabilityMeasure μ] in
theorem post_map (μ : Measure Ω) (hW : Measurable W) (σ : ℝ) (z : E) :
    (post μ W σ z).map W = post (μ.map W) id σ z := by
  have hm : Measurable fun x => ENNReal.ofReal (pdf σ (id x) z / density μ W σ z) := by
    have := measurable_pdf_left (W := id) measurable_id σ z
    fun_prop
  ext s hs
  rw [Measure.map_apply hW hs, post, post, density_map μ hW σ z,
    withDensity_apply _ (hW hs), withDensity_apply _ hs, setLIntegral_map hs hm hW]
  rfl

omit [IsProbabilityMeasure μ] in
theorem forecast_map (μ : Measure Ω) (hW : Measurable W) (hg : Measurable g)
    (σ : ℝ) (z : E) :
    forecast (μ.map W) id g σ z = forecast μ W (g ∘ W) σ z := by
  ext i
  rw [forecast, ← post_map μ hW, integral_map (f := fun x => g x i) hW.aemeasurable
    ((measurable_pi_apply i).comp hg).aestronglyMeasurable]
  rfl

omit [IsProbabilityMeasure μ] in
theorem forecast_congr (h : v =ᵐ[μ] g ∘ W) (σ : ℝ) (z : E) :
    forecast μ W v σ z = forecast μ W (g ∘ W) σ z := by
  ext i
  exact integral_congr_ae (((post_ac μ W σ z).ae_eq h).mono fun _ he =>
    congrFun he i)

theorem predictionLoss_map (hW : Measurable W) (hg : Measurable g)
    (hb : ∀ x i, |g x i| ≤ L) (h : v =ᵐ[μ] g ∘ W) (hσ : 0 < σ) :
    predictionLoss (μ.map W) id g σ = predictionLoss μ W v σ := by
  have : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have hm := (continuous_forecast (μ.map W) measurable_id hg hb hσ).measurable
  have hj := measurable_fst.prodMk (measurable_read (measurable_id (α := E)) σ)
  have he := (measurable_squareError hg hm).comp hj
  have hp := Measure.map_prod_map μ (noise ι) hW measurable_id
  rw [Measure.map_id] at hp
  rw [predictionLoss, predictionLoss, hp,
    integral_map (hW.prodMap measurable_id).aemeasurable
      (f := fun u => squareError (g u.1)
        (forecast (μ.map W) id g σ (read id σ u))) he.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_fst (ν := noise ι)).quasiMeasurePreserving.ae h] with u hu
  simp only [hu, forecast_map μ hW hg, forecast_congr h]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
