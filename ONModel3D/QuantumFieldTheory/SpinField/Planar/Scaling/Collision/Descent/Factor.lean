module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Pencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Support

/-! Two-sided factorization of the three-edge polynomial in
kelvin/descent.md (3). For each fixed long-edge count, rigidity in
the first short variable gives a polynomial identity in the second.
Interchanging the two signs then gives the second short factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Strip

open Polynomial Stable

variable {d : ℕ} {F : Data Bool} {j m n : ℕ}

/-- The single excluded specialization at t = -d does not affect the
identity of the polynomials in t, hence does not affect any coefficient. -/
theorem factor_left (hp : ∀ t : ℝ, t ≠ -(d:ℝ) → Pencil d (column d F t))
    (hj : j ≤ d) (hm : m ≤ d-j) (hn : n ≤ d-j) :
    weight F j m n = weight F j 0 n * (base d ^ (d-j)).coeff m := by
  let R (i : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (d-j+1), C (weight F j i k) * X^k
  have heval (i : ℕ) (hi : i ≤ d-j) (t : ℝ) : (R i).eval t = (column d F t j).coeff i := by
    simp only [R,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,column_coeff d F t j hi]
  have hrow : R m = R 0 * C ((base d ^ (d-j)).coeff m) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (-(d:ℝ))).infinite_compl.mono fun t ht => ?_
    simp only [Set.mem_ofPred_eq,eval_mul,eval_C,heval m hm,heval 0 (Nat.zero_le _)]
    conv_lhs => rw [(hp t ht).rigidity hj,coeff_C_mul]
  have hcoeff (i : ℕ) : (R i).coeff n = weight F j i n := by
    unfold R
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro k _ hk
      rw [coeff_C_mul_X_pow,ite_eq_right hk.symm]
  rw [← hcoeff m,hrow,coeff_mul_C,hcoeff 0]

theorem factor (hF : ∀ p n, F p n = F n p)
    (hp : ∀ t : ℝ, t ≠ -(d:ℝ) → Pencil d (column d F t))
    (hj : j ≤ d) (hm : m ≤ d-j) (hn : n ≤ d-j) :
    weight F j m n =
      weight F j 0 0 * (base d ^ (d-j)).coeff m * (base d ^ (d-j)).coeff n := by
  rw [factor_left hp hj hm hn,weight_symm hF j 0 n,factor_left hp hj hn (Nat.zero_le _)]
  exact mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Strip
