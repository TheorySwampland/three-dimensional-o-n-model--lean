module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
public import UniqueCFT.Observation.Gaussian

/-! Standard Gaussian prediction of a bounded binary score,
center-kernel/latent.md, lines 29–63. The argument only needs the
conditional density with respect to standard Gaussian measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Predictor (E : Type) [NormedAddCommGroup E] where
  value : E → ℝ
  continuous : Continuous value
  bound : ∀ z, |value z| ≤ 1

namespace Predictor

variable (R : Predictor E)

def error (v : E) (a : ℝ) : ℝ :=
  ∫ z, (R.value z - a)^2 * kernel v z ∂stdGaussian E

omit [BorelSpace E] in
theorem nonneg (v : E) (a : ℝ) : 0 ≤ R.error v a :=
  integral_nonneg fun z => mul_nonneg (sq_nonneg _) (kernel_pos v z).le

theorem integrable (v : E) (a : ℝ) :
    Integrable (fun z => (R.value z - a)^2 * kernel v z) (stdGaussian E) := by
  have hc : Continuous (fun z => (R.value z-a)^2 * kernel v z) :=
    ((R.continuous.sub continuous_const).pow 2).mul (continuous_kernel v)
  refine ((integrable_kernel v).const_mul ((1+|a|)^2)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le)]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((abs_sub (R.value z) a).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1+|a|)]
      exact add_le_add (R.bound _) le_rfl))) (kernel_pos _ _).le

theorem error_le (v : E) {a : ℝ} (ha : |a| ≤ 1) : R.error v a ≤ 4 := by
  refine (integral_mono (R.integrable v a) ((integrable_kernel v).const_mul 4) ?_).trans_eq ?_
  · intro z
    refine mul_le_mul_of_nonneg_right ?_ (kernel_pos _ _).le
    have h := (abs_sub (R.value z) a).trans (add_le_add (R.bound z) ha)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [sq_abs,show ((1:ℝ)+1)^2 = 4 by norm_num] using h'
  · rw [integral_const_mul,integral_kernel,mul_one]

end Predictor

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
