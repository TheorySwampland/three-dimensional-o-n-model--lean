module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Coefficient
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-! In a real Banach algebra the positive-coefficient series yields
a square root of the inverse of 1-x whenever ‖x‖ < 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

def half {R : Type*} [Ring R] [Algebra ℝ R] [TopologicalSpace R] (x : R) : R :=
  ∑' n : ℕ, coeff n • x ^ n

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {x : R}

theorem norm_summable (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖coeff n • x ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_norm_geometric_of_norm_lt_one hx)
  rw [norm_smul, Real.norm_of_nonneg (coeff_nonneg n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le n)

theorem coefficient_square (x : R) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (coeff p.1 • x ^ p.1) * (coeff p.2 • x ^ p.2) = x ^ n := by
  calc
    _ = ∑ p ∈ antidiagonal n, (coeff p.1 * coeff p.2) • x ^ n := by
      refine sum_congr rfl fun p hp => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, mem_antidiagonal.mp hp]
    _ = _ := by rw [← sum_smul, convolution, one_smul]

variable [CompleteSpace R]

theorem half_sum (hx : ‖x‖ < 1) : HasSum (fun n : ℕ => coeff n • x ^ n) (half x) :=
  (norm_summable hx).of_norm.hasSum

theorem half_square (hx : ‖x‖ < 1) : half x * half x = ∑' n : ℕ, x ^ n := by
  rw [half, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (norm_summable hx) (norm_summable hx)]
  exact tsum_congr (coefficient_square x)

theorem left_inverse (hx : ‖x‖ < 1) : half x * half x * (1-x) = 1 := by
  rw [half_square hx, geom_series_mul_neg x hx]

theorem right_inverse (hx : ‖x‖ < 1) : (1-x) * (half x * half x) = 1 := by
  rw [half_square hx, mul_neg_geom_series x hx]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
