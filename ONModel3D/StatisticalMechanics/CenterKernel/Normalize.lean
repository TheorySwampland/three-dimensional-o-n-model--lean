module

public import ONModel3D.StatisticalMechanics.CenterKernel.Prediction
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating out the intermediate Gaussian observation preserves
the weighted configuration integral, center-kernel/latent.md, lines 11–27. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian

variable {N : ℕ+}

theorem integrate_weight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Measure (SpinConfiguration N)) [IsFiniteMeasure p]
    {H : SpinConfiguration N → E} {F : SpinConfiguration N → ℝ}
    (hH : Continuous H) (hf : Continuous F) :
    Integrable (fun z => ∫ σ, F σ * kernel (H σ) z ∂p) (stdGaussian E) ∧
    (∫ z, ∫ σ, F σ * kernel (H σ) z ∂p ∂stdGaussian E) = ∫ σ, F σ ∂p := by
  let G (q : SpinConfiguration N × E) := F q.1 * kernel (H q.1) q.2
  have hc : Continuous G := by unfold G kernel; fun_prop
  have hi : Integrable G (p.prod (stdGaussian E)) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun σ => (integrable_kernel (H σ)).const_mul (F σ), ?_⟩
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos _ _),
      integral_const_mul, integral_kernel, mul_one]
    exact hf.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hi.integral_prod_right, (integral_prod_symm G hi).symm.trans
    ((integral_prod G hi).trans ?_)⟩
  simp only [G, integral_const_mul, integral_kernel, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
