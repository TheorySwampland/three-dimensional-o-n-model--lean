module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The three-dimensional Gaussian integral in the heat parameter.
The substitution `t = u⁻²` gives the Gaussian integral over the positive
half-line. The totalized integral also covers the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Real Set

theorem integral_heat_newton_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioi (0 : ℝ), (√(π / t)) ^ 3 * exp (-a / (4 * t))) = 2 * π ^ 2 / √a := by
  calc
    _ = ∫ u in Ioi (0 : ℝ), (2 * (√π) ^ 3) * exp (-(a / 4) * u ^ 2) := by
      rw [← integral_comp_rpow_Ioi _ (by norm_num : (-2 : ℝ) ≠ 0)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hp : 0 < u := hu
      have he : -a / (4 * (u ^ 2)⁻¹) = -(a / 4) * u ^ 2 := by
        field_simp
      rw [smul_eq_mul,show |(-2 : ℝ)| = 2 by norm_num,
        show (-2 : ℝ) - 1 = -3 by norm_num,Real.rpow_neg hp.le,Real.rpow_ofNat,
        Real.rpow_neg hp.le,Real.rpow_two,he,div_inv_eq_mul,Real.sqrt_mul Real.pi_nonneg,
        Real.sqrt_sq hp.le]
      field_simp
    _ = _ := by
      have hs : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
      rw [integral_const_mul,integral_gaussian_Ioi,Real.sqrt_div Real.pi_nonneg,
        Real.sqrt_div ha,hs,div_div_eq_mul_div]
      conv_rhs => rw [← Real.sq_sqrt Real.pi_nonneg]
      ring

theorem integral_heat_newton {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), (√(π / t)) ^ 3 * exp (-a / (4 * t))) = 2 * π ^ 2 / √a :=
  integral_heat_newton_of_nonneg ha.le

theorem integrable_heat_newton {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => (√(π / t)) ^ 3 * exp (-a / (4 * t))) (Ioi (0 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_heat_newton ha]
  positivity

theorem integral_heat_newton_zero :
    (∫ t in Ioi (0 : ℝ), (√(π / t)) ^ 3 * exp (-0 / (4 * t))) = 0 := by
  simpa using integral_heat_newton_of_nonneg (le_refl 0)

/-- The value at the pole comes from the convention for nonintegrable functions. -/
theorem not_integrable_heat_newton_zero :
    ¬ IntegrableOn (fun t => (√(π / t)) ^ 3 * exp (-0 / (4 * t))) (Ioi (0 : ℝ)) := by
  intro h
  apply (ne_of_gt ((integral_pos_iff_support_of_nonneg (fun _ => by positivity) h).mpr ?_))
    integral_heat_newton_zero
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) ?_)
  · rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · intro t ht
    have hp : 0 < t := ht
    exact Function.mem_support.mpr (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
