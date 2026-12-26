module

public import ONModel3D.StatisticalMechanics.Cylinder.Green.Mode
import Mathlib.Tactic

/-! Integrating the two exponentials against an integer mode produces a
real quadratic denominator. The identity holds also at frequency zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

def scale (s : ℝ) := 2*s*(1-Real.exp (-s))

theorem scale_pos (hs : 0 < s) : 0 < scale s :=
  mul_pos (mul_pos zero_lt_two hs) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)))

theorem rate_product (s : ℝ) (j : ℤ) :
    (↑((2*π*j:ℝ)^2 + s^2) : ℂ) = -(rate (-s) j) * rate s j := by
  rw [rate,rate, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  linear_combination ((↑(2*π*j:ℝ) : ℂ)^2) * Complex.I_sq

theorem rate_sum (hs : 0 < s) (j : ℤ) :
    (Complex.exp (-s : ℝ) - 1) / rate (-s) j +
      Complex.exp (-(s:ℂ)) * ((Complex.exp s - 1) / rate s j) =
        (↑(scale s * Shape.pole 1 (s^2) j) : ℂ) := by
  have ha : Complex.exp (-(s:ℂ)) * (Complex.exp s - 1) = 1 - Complex.exp (-(s:ℂ)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [← mul_div_assoc, ha, scale, Shape.pole, div_one, Complex.ofReal_mul,
    Complex.ofReal_div, rate_product, Complex.ofReal_one]
  have h₁ := rate_ne hs.ne' j
  have h₂ := rate_ne (neg_ne_zero.mpr hs.ne') j
  field_simp
  unfold rate
  push_cast
  ring

theorem fourier_profile (s : ℝ) (j : ℤ) (x : ℝ) :
    fourier (-j) (x : AddCircle (1:ℝ)) • profile s x =
      Complex.exp (rate (-s) j * x) +
        Complex.exp (-(s:ℂ)) * Complex.exp (rate s j * x) := by
  rw [fourier_coe_apply, smul_eq_mul, profile, mul_add, ← Complex.exp_add,
    mul_left_comm _ (Complex.exp (-(s:ℂ))), ← Complex.exp_add]
  unfold rate
  push_cast
  congr 2
  · ring
  congr 1
  ring

theorem coefficient (hs : 0 < s) (j : ℤ) :
    fourierCoeff (periodic s) j = (↑(scale s * Shape.pole 1 (s^2) j) : ℂ) := by
  have hf (a : ℝ) : Continuous (fun x : ℝ => Complex.exp (rate a j * x)) := by fun_prop
  have hg : Continuous (fun x : ℝ => Complex.exp (-(s:ℂ)) * Complex.exp (rate s j * x)) :=
    continuous_const.mul (hf s)
  rw [periodic, ContinuousMap.coe_mk, fourierCoeff_liftIco_eq]
  have h (x : ℝ) := fourier_profile s j x
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one] at h
  simp only [zero_add, fourierCoeffOn_eq_integral, fourier_coe_apply, sub_zero,
    Complex.ofReal_one, div_one, one_smul, h]
  rw [intervalIntegral.integral_add ((hf (-s)).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, rate_integral (neg_ne_zero.mpr hs.ne'),
    rate_integral hs.ne', rate_sum hs]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
