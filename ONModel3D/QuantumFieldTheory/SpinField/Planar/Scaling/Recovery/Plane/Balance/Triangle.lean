module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Diagonal factors in a triangular presentation of a three-matrix product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

variable {I : Type*} [Fintype I]

section Triangle

variable [LinearOrder I] {A B C R : Matrix I I ℝ}

theorem triangular_diag (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular)
    (i : I) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ hj
  rcases lt_or_gt_of_ne hj with he|he
  · rw [ha he,zero_mul]
  · rw [hb he,mul_zero]

/-- Resolve all input flags, including the last leg for which only the
product identity was given. -/
theorem triangular_cycle (hb : B.IsUpperTriangular) (hc : C.IsUpperTriangular)
    (hr : R.IsUpperTriangular) (hB : IsUnit B) (hC : IsUnit C) (hR : IsUnit R)
    (d : I → ℝ) (he : A*B*C*R = R * diagonal d) (i : I) :
    A i i * B i i * C i i = d i := by
  have htri := (hb.mul hc).mul hr
  have hunit := (hB.mul hC).mul hR
  let _ := hunit.invertible
  have hd : (diagonal d).IsUpperTriangular := blockTriangular_diagonal d
  have ha : A.IsUpperTriangular := by
    have hj : A * (B*C*R) = R * diagonal d := by
      rwa [← mul_assoc,← mul_assoc]
    have hh : A = R * diagonal d * (B*C*R)⁻¹ := by
      rw [← hj,Matrix.mul_inv_cancel_right_of_invertible]
    rw [hh]
    exact (hr.mul hd).mul (blockTriangular_inv_of_blockTriangular htri)
  have hri : R i i ≠ 0 := (IsUpperTriangular.det_ne_zero_iff hr).mp
    ((isUnit_iff_isUnit_det R).mp hR).ne_zero i
  apply mul_right_cancel₀ hri
  have hj := congrArg (fun M : Matrix I I ℝ => M i i) he
  change (A*B*C*R) i i = (R * diagonal d) i i at hj
  rw [triangular_diag ((ha.mul hb).mul hc) hr,triangular_diag (ha.mul hb) hc,
    triangular_diag ha hb,triangular_diag hr hd,diagonal_apply_eq,mul_comm (R i i)] at hj
  exact hj

end Triangle

/-- Two scalar Cauchy inequalities for the diagonal factors. -/
theorem diagonal_cost (a b c d : I → ℝ) (hd : ∀ i, a i * b i * c i = d i) :
    (∑ i, Real.sqrt |d i|)^4 ≤
      (∑ i, (a i)^2) * (∑ i, (c i)^2) * (∑ i, |b i|)^2 := by
  have h₁ : (∑ i, Real.sqrt |d i|)^2 ≤ (∑ i, |a i| * |c i|) * ∑ i, |b i| := by
    have hi (i : I) : Real.sqrt |d i| = Real.sqrt (|a i| * |c i|) * Real.sqrt |b i| := by
      rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),← hd,abs_mul,abs_mul,
        mul_right_comm]
    simp_rw [hi]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (|a i| * |c i|)) (fun i => Real.sqrt |b i|)
    simpa only [Real.sq_sqrt (abs_nonneg _),
      Real.sq_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _))] using h
  have h₂ : (∑ i, |a i| * |c i|)^2 ≤ (∑ i, (a i)^2) * ∑ i, (c i)^2 := by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => |a i|) (fun i => |c i|)
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
