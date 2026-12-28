module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Mixed moments on the unit circle. Convert the two half-integer
factors of the angular moment to double factorials. Reflection kills
each monomial with an odd exponent in either coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Spectator FixedCenter.Large.Plane

private theorem half_real (i : ℕ) :
    (half i).toReal = (Nat.doubleFactorial (2 * i - 1) : ℝ) / 2 ^ i := by
  induction i with
  | zero => simp [half]
  | succ i ih =>
    rw [half_succ_ofReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ih,
      show 2 * (i + 1) - 1 = 2 * i + 1 by omega, Nat.doubleFactorial_add_one, pow_succ]
    push_cast
    ring

private theorem circle (a b : ℕ) :
    (∫ η : Spin 2, η.val 0 ^ a * η.val 1 ^ b ∂sphereLaw 2) =
      ∫ z, XY.re z ^ a * XY.im z ^ b ∂XY.uniform := by
  rw [← XY.point_preserving.integral_comp XY.point.isClosedEmbedding.measurableEmbedding]
  simp only [re_point, im_point]

theorem even (i j : ℕ) :
    (∫ η : Spin 2, η.val 0 ^ (2 * i) * η.val 1 ^ (2 * j) ∂sphereLaw 2) =
      (Nat.doubleFactorial (2 * i - 1) : ℝ) * Nat.doubleFactorial (2 * j - 1) /
        (2 ^ (i + j) * (Nat.factorial (i + j) : ℝ)) := by
  have h := congrArg ENNReal.toReal (angleMoment_eq i j)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (angleMoment_nonneg _ _), ENNReal.toReal_natCast,
    ENNReal.toReal_mul, half_real, half_real, div_mul_div_comm, ← pow_add] at h
  rw [circle, div_mul_eq_div_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  simpa only [angleMoment, pow_mul] using h

theorem zero {a b : ℕ} (h : ¬ (Even a ∧ Even b)) :
    (∫ η : Spin 2, η.val 0 ^ a * η.val 1 ^ b ∂sphereLaw 2) = 0 := by
  rw [circle]
  rcases Nat.even_or_odd b with hb | hb
  · have ha : Odd a := Nat.not_even_iff_odd.mp fun ha => h ⟨ha,hb⟩
    have hneg := integral_mul_left_eq_self (μ := XY.uniform)
      (fun z : Circle => XY.re z ^ a * XY.im z ^ b) (-1)
    have hr (z : Circle) : XY.re (-1 * z) = -XY.re z := by simp [XY.re]
    have hi (z : Circle) : XY.im (-1 * z) = -XY.im z := by simp [XY.im]
    simp only [hr, hi, ha.neg_pow, hb.neg_pow] at hneg
    simp only [neg_mul, integral_neg] at hneg
    linarith only [hneg]
  · have hinv := integral_inv_eq_self (fun z : Circle => XY.re z ^ a * XY.im z ^ b) XY.uniform
    have hr (z : Circle) : XY.re z⁻¹ = XY.re z := by simp [XY.re]
    have hi (z : Circle) : XY.im z⁻¹ = -XY.im z := by simp [XY.im]
    simp only [hr, hi, hb.neg_pow, mul_neg, integral_neg] at hinv
    linarith only [hinv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment
