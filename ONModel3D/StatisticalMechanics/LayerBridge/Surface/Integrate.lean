module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Transfer
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the comparison of two conditional samples. The left update
acts on the first configuration, the right on the second, as in
os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integrate_transfer {F G : SpinConfiguration N → SpinConfiguration N → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    {C : ℝ} {D : Finset Site} (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (h : ∀ σ τ, (∫ ξ, F ξ τ ∂(updateLaw β D σ).toMeasure) ≤
      C * ∫ ξ, G σ ξ ∂(updateLaw β D τ).toMeasure) :
    (∫ σ, ∫ τ, F σ τ ∂ν.toMeasure ∂μ.toMeasure) ≤
      C * ∫ σ, ∫ τ, G σ τ ∂ν.toMeasure ∂μ.toMeasure := by
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (Function.uncurry F) (ρ.toMeasure.prod ν.toMeasure) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (Function.uncurry G) (μ.toMeasure.prod ν.toMeasure) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul]
  refine (integral_update_of_gibbs hμ D (hi μ).integral_prod_left).trans_le
    (integral_mono (integrable_update_of_gibbs hμ D (hi μ).integral_prod_left)
      (hj.integral_prod_left.const_mul C) fun σ => ?_)
  have hg : Integrable (G σ) ν.toMeasure :=
    (continuous_curry σ hG).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf := hi (updateLaw β D σ)
  refine (integral_integral_swap hf).trans_le ?_
  change _ ≤ C * ∫ τ, G σ τ ∂ν.toMeasure
  rw [integral_update_of_gibbs hν D hg, ← integral_const_mul]
  exact integral_mono hf.integral_prod_right
    ((integrable_update_of_gibbs hν D hg).const_mul C) (h σ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
