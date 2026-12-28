module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Quartic
import Mathlib.Tactic

/-! Fourth-order estimates for the terms produced by integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

theorem sub_four (x y : ℝ) : (x-y)^4 ≤ 8 * (x^4 + y^4) := by
  have h : (x-y)^2 ≤ 2 * (x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x^2-y^2)]

theorem mixed_four (x y z u : ℝ) :
    x^3 * (y + z) + 3 * x^2 * u ≤ x^4/2 + 64 * (y^4+z^4) + 9*u^2 := by
  have h₁ : x^3 * (y+z) ≤ x^4 / 8 + 2 * x^2 * (y+z)^2 := by
    nlinarith only [sq_nonneg (x^2 - 4*x*(y+z))]
  have h₂ : 2 * x^2 * (y+z)^2 ≤ x^4 / 8 + 8 * (y+z)^4 := by
    nlinarith only [sq_nonneg (x^2 - 8*(y+z)^2)]
  have h₃ : 3 * x^2 * u ≤ x^4 / 4 + 9 * u^2 := by
    nlinarith only [sq_nonneg (x^2 - 6*u)]
  have h₄ := sub_four y (-z)
  rw [sub_neg_eq_add, Even.neg_pow (by decide : Even 4)] at h₄
  linarith

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g h j : Ω → ℝ}

theorem integrable_on (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem fourth_parts (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hj : Continuous j)
    (he : (∫ σ, f σ ^ 4 ∂μ) =
      ∫ σ, f σ ^ 3 * (g σ + h σ) + 3 * f σ ^ 2 * j σ ∂μ) :
    (∫ σ, f σ ^ 4 ∂μ) ≤ 128 * ((∫ σ, g σ ^ 4 ∂μ) + (∫ σ, h σ ^ 4 ∂μ)) +
      18 * (∫ σ, j σ ^ 2 ∂μ) := by
  have h₁ : (∫ σ, f σ ^ 4 ∂μ) ≤
      ∫ σ, f σ ^ 4 / 2 + 64 * (g σ ^ 4 + h σ ^ 4) + 9 * j σ ^ 2 ∂μ :=
    he.trans_le (integral_mono (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))
      (fun σ => mixed_four (f σ) (g σ) (h σ) (j σ)))
  rw [integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    integral_div, integral_const_mul, integral_const_mul,
    integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))] at h₁
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
