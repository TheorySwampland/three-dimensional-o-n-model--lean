module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.BigOperators

/-! # The Hilbert–Schmidt step in a dyadic trace estimate -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexConjugate

variable {I : Type*} [Fintype I]

private theorem trace_gram_re (U : Matrix I I ℂ) :
    (Uᴴ*U).trace.re = ∑ p : I × I, ‖U p.1 p.2‖^2 := by
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type_right]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((starRingEnd ℂ) (U j i) * U j i).re = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem trace_gram_nonneg (U : Matrix I I ℂ) : 0 ≤ (Uᴴ*U).trace.re := by
  rw [trace_gram_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz for the trace of a product of two matrices. -/
theorem trace_cauchy (U V : Matrix I I ℂ) :
    ‖(U*V).trace‖^2 ≤ (Uᴴ*U).trace.re * (Vᴴ*V).trace.re := by
  have h : (U*V).trace = ∑ p : I × I, U p.1 p.2 * V p.2 p.1 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hswap : (∑ p : I × I, ‖V p.2 p.1‖^2) = ∑ p : I × I, ‖V p.1 p.2‖^2 :=
    (Equiv.prodComm I I).sum_comp fun p => ‖V p.1 p.2‖^2
  rw [h, trace_gram_re U, trace_gram_re V, ← hswap]
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : I × I => ‖U p.1 p.2‖) (fun p => ‖V p.2 p.1‖))
  simpa only [norm_mul] using
    (norm_sum_le Finset.univ (fun p : I × I => U p.1 p.2 * V p.2 p.1))

variable [DecidableEq I]

theorem trace_mul_pow_gram (A B : Matrix I I ℂ) (hA : A.IsHermitian) (a : ℕ) :
    ((B*A^a)ᴴ*(B*A^a)).trace = (Bᴴ*B*A^(a+a)).trace := by
  rw [conjTranspose_mul, (hA.pow a).eq]
  calc
    _ = (A^a*(Bᴴ*B*A^a)).trace := by simp only [mul_assoc]
    _ = ((Bᴴ*B*A^a)*A^a).trace := trace_mul_comm _ _
    _ = _ := by rw [pow_add, mul_assoc]

/-- Split the Hermitian power into two factors for one Hilbert–Schmidt estimate. -/
theorem trace_mul_pow_step (A B : Matrix I I ℂ) (hA : A.IsHermitian) (a b : ℕ) :
    ‖(B*A^(a+b)).trace‖^2 ≤ (Bᴴ*B*A^(a+a)).trace.re * (A^(b+b)).trace.re := by
  have h := trace_cauchy (B*A^a) (A^b)
  rw [trace_mul_pow_gram A B hA a, (hA.pow b).eq, ← pow_add] at h
  rw [pow_add, ← mul_assoc]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
