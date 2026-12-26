module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic

/-! The imaginary part of the cotangent expansion gives the scalar resolvent of the time circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Complex
variable {a : ℝ}

theorem imaginary_regular (ha : 0 < a) : (a : ℂ) * I ∈ Complex.integerComplement := by
  rintro ⟨n,hn⟩
  have h := congrArg Complex.im hn
  simp only [Complex.intCast_im, Complex.mul_I_im, Complex.ofReal_re] at h
  exact ha.ne h

theorem imaginary_term (a : ℝ) (n : ℕ) :
    (cotTerm ((a:ℂ) * I) n).im = -2 * a * (1 / (a^2 + ((n : ℝ) + 1)^2)) := by
  simp only [cotTerm, Complex.add_im, Complex.div_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.natCast_im,
    Complex.natCast_re, Complex.mul_I_im, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, zero_div, zero_add, add_zero, sub_zero, zero_sub, neg_zero, one_mul, neg_mul_neg]
  rw [add_comm (a^2), sq, sq]
  ring

theorem imaginary_div (x y : ℝ) :
    ((x : ℂ) / ((y : ℂ) * I)).im = -(x / y) := by
  rw [div_mul_eq_div_div, Complex.div_I, Complex.neg_im, Complex.mul_I_im,
    ← Complex.ofReal_div, Complex.ofReal_re]

theorem imaginary_cotangent (a : ℝ) :
    ((π : ℂ) * Complex.cot (π * (a * I)) - 1 / (a * I)).im =
      -π * ((Real.exp (-(2 * π * a)) + 1) / (1 - Real.exp (-(2 * π * a)))) + 1 / a := by
  have he : 2 * (π : ℂ) * I * (a * I) = ((-(2 * π * a) : ℝ) : ℂ) := by
    push_cast
    rw [show 2 * (π:ℂ) * I * (a * I) = 2 * π * a * (I * I) by ring, Complex.I_mul_I]
    ring
  rw [Complex.cot_pi_eq_exp_ratio, he, ← Complex.ofReal_exp, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    mul_comm I, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, imaginary_div,
    imaginary_div]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
