module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint and independent expectations of the two supporting
scores add up to the exact conditional Hellinger loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface
open Relay Relay.Angle

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site} {β : ℝ}

theorem loss (hi : Invariant β μ C) (hu : InRegion β D μ) (hc : C ⊆ D) :
    (∫ σ, Distance.square.score β μ D C σ ∂μ.toMeasure) =
      (∫ σ, score β μ D C slope σ σ ∂μ.toMeasure) +
        ∫ σ, ∫ τ, score β μ D C intercept σ τ ∂μ.toMeasure ∂μ.toMeasure := by
  have hf := test hi hc (le_refl _) slope_continuous
  have hg := test hi hc (le_refl _) intercept_continuous
  let d := signAverage β μ D C
  have hpos (τ y) : 0 < d τ y := signAverage_pos _ _ _ _ _ _
  have h : Continuous d.uncurry := joint_signAverage _ _ _ _
  let b (τ : SpinConfiguration 2) (y : Pattern 2 C) := slope (d τ y) * d τ y
  have hb : Continuous b.uncurry :=
    (slope_continuous.comp_continuous h (fun a => hpos a.1 a.2)).fun_mul h
  have h₁ := hb.integrable_of_hasCompactSupport (μ := μ.toMeasure.prod (base μ C))
    (.of_compactSpace _)
  have h₂ := hg.continuous.integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod μ.toMeasure) (.of_compactSpace _)
  have h₃ : Integrable (fun τ => ∫ y, b τ y ∂base μ C) μ.toMeasure := h₁.integral_prod_left
  have h₄ : Integrable (fun τ => ∫ σ, score β μ D C intercept σ τ ∂μ.toMeasure)
      μ.toMeasure := h₂.integral_prod_right
  rw [diagonal hf (hu _ le_rfl), integral_integral_swap h₂]
  simp_rw [← sign_integral hi (hu _ hc).window hc slope_continuous]
  change _ = (∫ τ, ∫ y, b τ y ∂base μ C ∂μ.toMeasure) + _
  rw [← integral_add h₃ h₄]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have hi' : Continuous (fun y => intercept (d τ y)) :=
    intercept_continuous.comp_continuous (continuous_curry τ h) (hpos τ)
  have hi₁ : Integrable (b τ) (base μ C) :=
    (continuous_curry τ hb).integrable_of_hasCompactSupport (μ := base μ C)
    (.of_compactSpace _)
  have hi₂ := hi'.integrable_of_hasCompactSupport (μ := base μ C) (.of_compactSpace _)
  have hi₃ : (∫ σ, score β μ D C intercept σ τ ∂μ.toMeasure) =
      ∫ y, intercept (d τ y) ∂base μ C := by
    rw [base,integral_map (continuous_read _).measurable.aemeasurable
      hi'.aestronglyMeasurable]
    rfl
  dsimp only
  rw [Distance.score,hi₃,← integral_add hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change Distance.square.gap (d τ y) 1 = b τ y + intercept (d τ y)
  rw [Distance.gap,Real.sqrt_one]
  exact (tangent_eq (hpos τ y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
