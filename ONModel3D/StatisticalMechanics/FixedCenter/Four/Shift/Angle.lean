module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Moment
import Mathlib.Tactic.Linarith

/-! Applying the partition lattice inequality to the two opposite
affine perturbations gives the common exponential shifts of (9).
Their centering factors cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (rotor_partition_lattice)

variable {I E : Type} [Fintype I] [Fintype E] {A l : E → ℝ} {y : ℝ}

private theorem exp_lower (hy : 0 < y) (hy' : y < 1/4) :
    Real.exp (-2*y) ≤ 1 - y := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1-y := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*y)) hp,hy,
    mul_lt_mul_of_pos_left hy' hy]

theorem change_pair (q : E → XY.Charge I) (ha : ∀ e, 0 ≤ A e) (hl : ∀ e, |l e| ≤ 1)
    (hy : 0 < y) (hy' : y < 1/4) :
    XY.partition q (change A l y) 1 * XY.partition q (change A l (-y)) 1 ≤
      XY.partition q (fun e => Real.exp (-2*y) * A e) 1 *
      XY.partition q (fun e => Real.exp (2*y) * A e) 1 := by
  refine rotor_partition_lattice q (fun e => mul_nonneg (Real.exp_pos _).le (ha e)) ?_ ?_ ?_
  · intro e
    apply mul_le_mul_of_nonneg_right _ (ha e)
    exact (exp_lower hy hy').trans (by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hl e)).1 hy.le])
  · intro e
    apply mul_le_mul_of_nonneg_right _ (ha e)
    exact (exp_lower hy hy').trans (by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hl e)).2 hy.le])
  · intro e
    simp only [Pi.sub_apply, change, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (ha e)
    linarith only [Real.add_one_le_exp (2*y), Real.add_one_le_exp (-2*y)]

theorem exp_gap (q : E → XY.Charge I) (A : E → ℝ) (y : ℝ) :
    Real.exp (gap q A y) =
      XY.partition q (fun e => Real.exp (-2*y) * A e) 1 *
      XY.partition q (fun e => Real.exp (2*y) * A e) 1 / (XY.partition q A 1)^2 := by
  rw [gap, Real.exp_sub, Real.exp_add, two_mul (G q A), Real.exp_add, mul_comm]
  simp only [G, Real.exp_log (XY.partition_pos _ _ _), sq]

theorem angle_mgf (q : E → XY.Charge I) (ha : ∀ e, 0 ≤ A e) (hl : ∀ e, |l e| ≤ 1)
    (hy : 0 < y) (hy' : y < 1/4) :
    XY.angleAverage q A 1 (fun x => Real.exp (y * score q A l x)) ≤ Real.exp (gap q A y) := by
  refine (le_mul_of_one_le_right (zero_le_one.trans (one_le_moment q A l y))
    (one_le_moment q A l (-y))).trans ?_
  rw [moment_product, exp_gap]
  exact div_le_div_of_nonneg_right (change_pair q ha hl hy hy') (sq_nonneg _)

theorem angle_test (q : E → XY.Charge I) (ha : ∀ e, 0 ≤ A e) (hl : ∀ e, |l e| ≤ 1)
    (hy : 0 < y) (hy' : y < 1/4) :
    XY.angleAverage q A 1 (fun x => Real.exp (y * score q A l x - gap q A y)) ≤ 1 := by
  have he := angle_mgf q ha hl hy hy'
  rw [XY.angleAverage] at he ⊢
  simp only [Real.exp_sub, div_mul_eq_mul_div, integral_div]
  rw [div_right_comm]
  exact (div_le_one (Real.exp_pos _)).mpr he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
