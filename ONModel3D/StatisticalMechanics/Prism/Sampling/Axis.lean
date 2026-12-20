module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Decay
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The imaginary-axis transform and its first absolute moment in
ising-ii/prism/sampling.md, lines 32–37 and 72–82. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex
open scoped ContDiff

variable {h : ℝ → ℂ}

theorem norm_axis_le (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (y : ℝ) :
    ‖laplace h (y * I)‖ ≤ decayConstant h / (1 + y^2) := by
  simpa using norm_laplace_le_of_tsupport hc hs (y * I) 0 (fun _ _ => by simp)

theorem integrable_axis (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    Integrable (fun y : ℝ => laplace h (y * I)) := by
  have hcont : Continuous (fun y : ℝ => laplace h (y * I)) :=
    (differentiable_laplace_compact hc.continuous hs).continuous.comp
      (continuous_ofReal.mul continuous_const)
  exact (integrable_inv_one_add_sq.const_mul (decayConstant h)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y => (norm_axis_le hc hs y).trans_eq (div_eq_mul_inv _ _))

theorem integral_norm_axis_le (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    (∫ y : ℝ, ‖laplace h (y * I)‖) ≤ decayConstant h * Real.pi := by
  refine (integral_mono (integrable_axis hc hs).norm
    (integrable_inv_one_add_sq.const_mul (decayConstant h))
    (fun y => (norm_axis_le hc hs y).trans_eq (div_eq_mul_inv _ _))).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem norm_axis_deriv (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (y : ℝ) :
    ‖laplace (deriv h) (y * I)‖ = |y| * ‖laplace h (y * I)‖ := by
  rw [laplace_deriv hc hs, norm_mul, norm_neg, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]

theorem integrable_axis_moment (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    Integrable (fun y : ℝ => |y| * ‖laplace h (y * I)‖) := by
  simp_rw [← norm_axis_deriv hc hs]
  exact (integrable_axis (contDiff_infty_iff_deriv.mp hc).2 hs.deriv).norm

theorem integral_axis_moment_le (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    (∫ y : ℝ, |y| * ‖laplace h (y * I)‖) ≤ decayConstant (deriv h) * Real.pi := by
  simp_rw [← norm_axis_deriv hc hs]
  exact integral_norm_axis_le (contDiff_infty_iff_deriv.mp hc).2 hs.deriv

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
