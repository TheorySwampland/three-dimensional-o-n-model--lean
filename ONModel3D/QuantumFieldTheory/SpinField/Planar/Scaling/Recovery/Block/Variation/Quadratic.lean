module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Definition
import Mathlib.Tactic.Linarith

/-! The mean absolute error of a bounded prediction is controlled
by its mean squared error under a probability measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {η : ℝ}

theorem quadratic (hi : Integrable X μ) (hb : ∀ᵐ x ∂μ, |X x| ≤ 1) (he : 0 < η)
    (h : (∫ x, X x ^ 2 ∂μ) < η ^ 2) :
    (∫ x, |X x| ∂μ) ≤ η := by
  have hs : Integrable (fun x => X x ^ 2) μ := by
    refine Integrable.of_bound ((hi.aemeasurable.pow_const 2).aestronglyMeasurable) 1 ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx
  have hl : Integrable (fun x => 2 * η * |X x|) μ := hi.abs.const_mul _
  have hz : (∫ x, 2 * η * |X x| ∂μ) ≤ ∫ x, X x ^ 2 + η ^ 2 ∂μ := by
    refine integral_mono hl (hs.add (integrable_const _)) fun x => ?_
    change 2 * η * |X x| ≤ X x ^ 2 + η ^ 2
    linarith only [sq_nonneg (|X x| - η),sq_abs (X x)]
  rw [integral_const_mul,integral_add hs (integrable_const _),integral_const,
    probReal_univ,one_smul] at hz
  apply le_of_mul_le_mul_left _ he
  linarith only [hz,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
