module

public import UniqueCFT.Observation.Gaussian
import Mathlib.Tactic.Ring

/-! Gaussian affinity for the two shifted observations in
center-kernel/latent.md, lines 38–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian

theorem affinity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v w : E) :
    (∫ z, Real.sqrt (kernel v z) * Real.sqrt (kernel w z) ∂stdGaussian E) =
      Real.exp (-‖v-w‖^2/8) := by
  have hs (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a/2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq, ← Real.exp_add, add_halves]
  have he (z : E) : Real.sqrt (kernel v z) * Real.sqrt (kernel w z) =
      Real.exp (-‖v-w‖^2/8) * kernel ((2:ℝ)⁻¹ • (v+w)) z := by
    rw [kernel_smul, kernel, kernel, hs, hs, ← Real.exp_add, ← Real.exp_add,
      inner_add_left, norm_add_sq_real, norm_sub_sq_real]
    congr 1
    ring
  simp only [he, integral_const_mul, integral_kernel, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
