module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Scalar comparison of two density readings against one real predictor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare

open scoped Real

variable {p q : ℝ}

theorem roots (hp : 0 ≤ p) (hq : 0 ≤ q) :
    q ≤ 2 * (√p - √q)^2 + 2*p := by
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (√q - 2 * √p)]

theorem small_density (hp : 0 ≤ p) (hl : 1/2 ≤ q) (hh : q ≤ 3/2) (g u : ℝ) :
    (2*g*u - u^2)*p ≤ 2*(g^2 * (√p - √q)^2) + 3*g^2 := by
  have hq : 0 ≤ q := by linarith
  have he : p ≤ 2 * (√p - √q)^2 + 3 := by
    rw [← neg_sub (√q), neg_sq]
    linarith only [roots hq hp,hh]
  linarith only [mul_nonneg (sq_nonneg (g-u)) hp, mul_le_mul_of_nonneg_left he (sq_nonneg g)]

theorem large_density (hp : 0 ≤ p) (hl : 1/2 ≤ q) (hh : q ≤ 3/2) (g u : ℝ) :
    (2*g*u - u^2)*p ≤ 2*u*(g*q) + (3*u^2/64 - u^2/2*p) +
      64*(g^2 * (√p - √q)^2) := by
  have hq : 0 ≤ q := by linarith
  have hr : (√p + √q)^2 ≤ 32*p + 3 := by
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,sq_nonneg (√p - √q),hh,hp]
  have hd : p-q = (√p - √q)*(√p + √q) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hp,Real.sq_sqrt hq]
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg u),
    congrArg (fun x => 2*u*g*x) hd, sq_nonneg (8*g*(√p-√q) - u/8*(√p+√q))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare
end
