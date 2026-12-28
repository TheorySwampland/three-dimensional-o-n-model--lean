module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Weight
import Mathlib.Tactic.Ring

/-! The two signs of the quadrature partner on opposite edges.
On the diameter the mixed term vanishes. On the arc the mixed
term is exactly the posterior variation in the scalar optimizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Polynomial
open scoped Real ComplexConjugate

def power (P M : ℝ) (x y : ℂ) :=
  ‖x‖^2 + 2 * P * (conj x * y).re + M^2 * ‖y‖^2

def gram (e : ℂ) (P M : ℝ) (w : Fin 4 → ℂ) :=
  power P M (w 0 + e * w 1) (w 2 + e * w 3)

theorem power_mul (P M : ℝ) (x y : ℂ) :
    power P M x (y*x) = ‖x‖^2 * (1 + 2 * P * y.re + M^2 * ‖y‖^2) := by
  rw [power, show conj x * (y*x) = y * (x * conj x) by ring, mul_conj,
    normSq_eq_norm_sq, Complex.mul_re, ofReal_re, ofReal_im, norm_mul]
  ring

namespace Param
variable (a : Param)

theorem rotate (z e : ℂ) (he : e*e = -1) :
    a.scalar z 2 + e * a.scalar z 3 =
      e*a.test z * (a.scalar z 0 + e * a.scalar z 1) := by
  change a.test z * a.second z + e * (a.test z * a.first z) =
    e * a.test z * (a.first z + e * -a.second z)
  simp only [mul_add, show e * a.test z * (e * -a.second z) =
    e*e * (a.test z * -a.second z) by ring, he]
  ring

theorem low (z : ℂ) :
    a.scalar z 0 + I * a.scalar z 1 = exp (model 0 a.b a.p (-a.q) z) := by
  change a.first z + I * -a.second z = _
  rw [model, Complex.exp_add, mul_comm I (aeval z (-a.q)), exp_mul_I]
  simp only [map_neg, Complex.cos_neg, Complex.sin_neg, first, second, radial, model, map_zero,
    mul_zero, add_zero]
  ring

theorem high (z : ℂ) :
    a.scalar z 0 + -I * a.scalar z 1 = exp (model 0 a.b a.p a.q z) := by
  change a.first z + -I * -a.second z = _
  rw [model, Complex.exp_add, mul_comm I, exp_mul_I]
  simp only [first, second, radial, model, map_zero, mul_zero, add_zero]
  ring

theorem real_part (u : ℝ) :
    (model 0 a.b a.p (-a.q) u).re = basePart a.b a.p u := by
  have he (p : ℝ[X]) : aeval (u : ℂ) p = ((p.eval u : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  simp only [model, he, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, basePart, sq,
    mul_im]
  ring

theorem diameter (F : ℝ → ℝ) (s c u P M : ℝ) :
    diameterNorm F s c u * gram I P M (a.scalar u) =
      1 + lowerExcess F s c a.b a.p a.v M a.t u := by
  have he : aeval (u : ℂ) a.v = ((a.v.eval u : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  rw [gram, a.rotate _ _ I_mul_I, power_mul, a.low, norm_exp, ← Real.exp_natCast_mul,
    a.real_part, test, he, norm_mul, norm_mul, norm_I, norm_real, norm_real]
  simp only [lowerExcess, mul_re, mul_im, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
    add_zero, mul_pow, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat]
  ring

theorem arc (F P : ℝ → ℝ) (s c r M : ℝ) :
    arcNorm F s c r * gram (-I) (P (s + top c r)) M (a.scalar (conj (rim r))) =
      1 + upperExcess F P s c a.b a.p a.q a.v M a.t r := by
  rw [gram, a.rotate _ _ (by simp), power_mul, a.high, norm_exp, ← Real.exp_natCast_mul,
    test, aeval_conj, norm_mul, norm_neg, norm_I, norm_mul, norm_real, norm_conj]
  simp only [upperExcess, arcPart, cross, direction, charge, mul_re, mul_im, ofReal_im,
    ofReal_re, neg_re, neg_im, conj_re, conj_im, I_re, I_im, zero_mul, add_zero,
    sub_zero, mul_pow, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat]
  ring

end Param
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
