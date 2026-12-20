module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Group.ForwardDiff

/-! The normalized Laguerre polynomial of continuity/cone-source.md,
lines 48–67, before homogenization. The alternating sum for its
orthogonality follows from the vanishing higher forward difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

def laguerre (ν : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m+1), C ((m.choose j : ℝ) / (ascPochhammer ℝ j).eval ν) * (-X)^j

theorem eval_laguerre (ν : ℝ) (m : ℕ) (x : ℝ) :
    (laguerre ν m).eval x =
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) / (ascPochhammer ℝ j).eval ν * (-x)^j := by
  simp only [laguerre, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, eval_X]

theorem laguerre_zero (ν : ℝ) (m : ℕ) : (laguerre ν m).eval 0 = 1 := by
  rw [eval_laguerre, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

theorem coeff_laguerre (ν : ℝ) {m j : ℕ} (hj : j ≤ m) :
    (laguerre ν m).coeff j =
      (m.choose j : ℝ) / (ascPochhammer ℝ j).eval ν * (-1:ℝ)^j := by
  have he (i : ℕ) : (-X : ℝ[X])^i = C ((-1:ℝ)^i) * X^i := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  rw [laguerre, finsetSum_coeff, Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [he, coeff_C_mul, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hi
    rw [he, coeff_C_mul, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi), mul_zero]

theorem laguerre_degree {ν : ℝ} (hν : 0 < ν) (m : ℕ) : (laguerre ν m).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · unfold laguerre
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_neg, natDegree_X, mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · rw [coeff_laguerre ν (le_refl m), Nat.choose_self, Nat.cast_one]
    exact mul_ne_zero (div_ne_zero one_ne_zero (ascPochhammer_pos m ν hν).ne')
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem alternating_sum (P : ℝ[X]) (ν : ℝ) {m : ℕ} (hd : P.natDegree < m) :
    ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * (-1:ℝ)^j * P.eval (ν+j) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd) ν
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  refine Eq.trans ?_ (show (-1:ℝ)^m * _ = 0 from (congrArg ((-1:ℝ)^m * ·) h).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (-1:ℝ)^m * (-1:ℝ)^(m-j) = (-1:ℝ)^j := by
    rw [← pow_add, show m + (m-j) = 2*(m-j) + j by omega, pow_add, pow_mul]
    simp
  rw [nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, ← mul_assoc, ← mul_assoc, he, mul_comm ((m.choose j):ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
