module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Triangle

/-! Expand the pencil into its three edge multiplicities before
evaluating it. Differentiation in the short variable marks one of the
m edges and leaves the other two multiplicities unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable Polynomial

variable (d : ℕ) (F : Data Bool)

theorem column_degree (t : ℝ) (j : ℕ) : (column d F t j).natDegree ≤ d-j := by
  unfold column
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hm))

theorem column_coeff (t : ℝ) (j : ℕ) {m : ℕ} (hm : m ≤ d-j) :
    (column d F t j).coeff m =
      ∑ n ∈ Finset.range (d-j+1), weight F j m n * t^n := by
  rw [column, finsetSum_coeff, Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right hk.symm]

private theorem line_monomials (r t : ℝ) :
    line d (column d F t) r =
      ∑ j ∈ Finset.range (d+1), ∑ m ∈ Finset.range (d-j+1),
        ∑ n ∈ Finset.range (d-j+1), C (weight F j m n * r^j * t^n) * X^m := by
  simp only [line, column, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  ac_rfl

theorem aeval_line (r t : ℝ) (s : ℂ) :
    aeval s (line d (column d F t) r) = triangle d (power F r t s) := by
  rw [line_monomials]
  simp only [triangle, power, map_sum, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]

theorem aeval_derivative (r t : ℝ) (s : ℂ) :
    aeval s (derivative (line d (column d F t) r)) = triangle d (slope F r t s) := by
  rw [line_monomials]
  simp only [map_sum, derivative_C_mul_X_pow]
  simp only [triangle, slope, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap,
    map_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
