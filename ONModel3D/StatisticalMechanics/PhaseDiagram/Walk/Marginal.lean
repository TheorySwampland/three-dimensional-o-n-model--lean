module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Circle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Successor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The odd and even moments of one cosine under the normalized
angular measure, ising-ii/random.md, lines 126–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

private theorem cos_step (n : ℕ) :
    (∫ x : Angle, cos x.val ^ (n+2) ∂circle) =
      ((n:ℝ)+1) / (n+2) * ∫ x : Angle, cos x.val ^ n ∂circle := by
  rw [integral_circle (f := fun x => cos x ^ (n+2)) (continuous_cos.pow _),
    integral_circle (f := fun x => cos x ^ n) (continuous_cos.pow _),
    integral_cos_pow n, sin_neg, sin_pi, neg_zero, mul_zero, mul_zero, sub_zero, zero_div,
    zero_add, mul_div_assoc]

theorem integral_cos_even (n : ℕ) :
    (∫ x : Angle, cos x.val ^ (2*n) ∂circle) = ((2*n).choose n : ℝ) / 4^n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, cos_step, ih, pow_succ]
    have h : ((n:ℝ)+1) * (Nat.centralBinom (n+1) : ℝ) =
        2 * (2*n+1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    push_cast
    field_simp
    linarith only [h]

theorem integral_cos_odd (n : ℕ) :
    (∫ x : Angle, cos x.val ^ (2*n+1) ∂circle) = 0 := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, zero_add, integral_circle (f := fun x => cos x ^ 1) (continuous_cos.pow _)]
    simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, cos_step, ih, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
