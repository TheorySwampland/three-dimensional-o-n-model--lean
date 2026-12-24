module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quench
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-! The signs of both colours given the environment, for all measurable functions.
The identity for continuous functions determines the law, so it extends to
every nonnegative measurable function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory ProbabilityTheory
open Color
open Mark (Axes)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_painting (E : Axes N) : Continuous
    fun p : SpinConfiguration N × (Site → Bool) × (Site → Bool) =>
      paint E p.2.1 p.2.2 (cover E p.1) := by
  have h1 : Continuous fun p : SpinConfiguration N × (Site → Bool) × (Site → Bool) =>
      (p.2.1, p.2.2, cover E p.1) := by
    refine Continuous.prodMk (continuous_fst.comp continuous_snd)
      (Continuous.prodMk (continuous_snd.comp continuous_snd) ?_)
    exact (continuous_cover E).comp continuous_fst
  have h2 := (continuous_paint E).comp h1
  exact h2

/-- The disintegration for every nonnegative measurable function. -/
theorem lintegral_quench (hβ : 0 ≤ β) (h : Disintegrates β s E ν)
    {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F σ ∂ν.toMeasure = ∫⁻ σ, ∫⁻ ω, ∫⁻ ζ, F (paint E ω ζ (cover E σ))
      ∂(Frozen.law β s (amplitude E.q σ)).toMeasure
        ∂(Frozen.law β s (amplitude E.p σ)).toMeasure ∂ν.toMeasure := by
  let κ := signKernel hβ s (Local.axisP E) ×ₖ signKernel hβ s (Local.axisQ E)
  let μ := (ν.toMeasure ⊗ₘ κ).map fun p => paint E p.2.1 p.2.2 (cover E p.1)
  have hm := (continuous_painting E).measurable
  have hκ (σ : SpinConfiguration N) : κ σ = (Frozen.law β s (amplitude E.p σ)).toMeasure.prod
      (Frozen.law β s (amplitude E.q σ)).toMeasure := Kernel.prod_apply _ _ _
  have he : ν.toMeasure = μ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    have hG := G.continuous.measurable.comp hm
    have hi : Integrable (fun p => G (paint E p.2.1 p.2.2 (cover E p.1))) (ν.toMeasure ⊗ₘ κ) :=
      Integrable.of_bound hG.aestronglyMeasurable ‖G‖ (.of_forall fun p => G.norm_coe_le_norm _)
    rw [h G G.continuous, integral_map hm.aemeasurable
      G.continuous.aestronglyMeasurable, Measure.integral_compProd hi]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h1 : Integrable (fun p : (Site → Bool) × (Site → Bool) =>
        G (paint E p.1 p.2 (cover E σ))) ((Frozen.law β s (amplitude E.p σ)).toMeasure.prod
          (Frozen.law β s (amplitude E.q σ)).toMeasure) :=
      Integrable.of_bound (hG.comp measurable_prodMk_left).aestronglyMeasurable ‖G‖
        (.of_forall fun p => G.norm_coe_le_norm _)
    dsimp only
    rw [hκ, integral_prod _ h1]
    rfl
  have hFm : Measurable fun p : SpinConfiguration N × (Site → Bool) × (Site → Bool) =>
      F (paint E p.2.1 p.2.2 (cover E p.1)) := hF.comp hm
  calc ∫⁻ σ, F σ ∂ν.toMeasure = ∫⁻ σ, F σ ∂μ := by rw [← he]
    _ = ∫⁻ σ, ∫⁻ p, F (paint E p.1 p.2 (cover E σ)) ∂κ σ ∂ν.toMeasure := by
      rw [lintegral_map hF hm, Measure.lintegral_compProd hFm]
    _ = _ := lintegral_congr fun σ => by
      rw [hκ]
      exact lintegral_prod _ (hFm.comp measurable_prodMk_left).aemeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
