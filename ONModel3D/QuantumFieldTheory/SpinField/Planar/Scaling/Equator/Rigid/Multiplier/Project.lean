module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Sine
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative price of a polynomial variation is its first
coefficient. This is exactly the mean of its real trace on the upper
edge, in the flattened boundary coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set MeasureTheory Complex Polynomial
open scoped Real

private theorem height_angle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    height ((1 - Real.cos t) / 2) = Real.sin t := by
  have he := Real.sin_sq_add_cos_sq t
  rw [height, show (1 - Real.cos t) / 2 * (1 - (1 - Real.cos t) / 2) =
      (Real.sin t / 2) ^ 2 by nlinarith only [he],
    Real.sqrt_sq (div_nonneg (Real.sin_nonneg_of_mem_Icc ht) zero_le_two)]
  ring

theorem rim_angle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    rim ((1 - Real.cos t) / 2) = Complex.exp ((-t : ℝ) * I) := by
  apply Complex.ext
  · rw [rim_re, exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [rim_im, height_angle ht, exp_ofReal_mul_I_im, Real.sin_neg]

theorem rim_sine (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    -((rim ((1 - Real.cos t) / 2)) ^ n).im = Real.sin (n * t) := by
  rw [rim_angle ht, ← Complex.exp_natCast_mul, show (n : ℂ) * (((-t : ℝ) : ℂ) * I) =
      ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]

theorem rim_projection (n : ℕ) :
    (∫ r in Ioo (0 : ℝ) 1, -((rim r) ^ n).im) = if n = 1 then π / 4 else 0 := by
  have hc : Continuous (fun r => -((rim r) ^ n).im) :=
    (continuous_im.comp (continuous_rim.pow n)).neg
  rw [angle_substitution hc, ← sine_project]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_pos.le] at ht
  exact congrArg (· * (Real.sin t / 2)) (rim_sine n ht)

theorem trace_continuous (p : ℝ[X]) : Continuous (fun r => -(aeval (rim r) p).im) :=
  (continuous_im.comp (p.continuous_aeval.comp continuous_rim)).neg

theorem projection (p : ℝ[X]) :
    (∫ r in Ioo (0 : ℝ) 1, -(aeval (rim r) p).im) = π / 4 * p.coeff 1 := by
  have hi (p : ℝ[X]) : IntegrableOn (fun r => -(aeval (rim r) p).im) (Ioo (0 : ℝ) 1) :=
    ((trace_continuous p).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_im, neg_add, integral_add (hi p) (hi q), hp, hq,
      coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap, mul_im, ofReal_re,
      ofReal_im, zero_mul, add_zero, ← mul_neg, integral_const_mul, rim_projection, coeff_C_mul_X_pow]
    by_cases hn : n = 1
    · simp [hn, mul_comm]
    simp [hn, Ne.symm hn]

theorem Represents.integral {p q : ℝ[X]} (h : Represents q p) :
    (∫ r in Ioo (0 : ℝ) 1, height r * q.eval r) = π / 4 * p.coeff 1 :=
  (setIntegral_congr_fun measurableSet_Ioo
    (fun r hr => (h.2 r (Ioo_subset_Icc_self hr)).symm)).trans (projection p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
