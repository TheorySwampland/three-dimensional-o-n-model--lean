module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The trace comparison for a single reflection of finite real matrix
tables. Both traces reduce to sums indexed by pairs of table entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix Finset
open scoped Kronecker

def reflected {I J : Type*} [Fintype J] (X : J → Matrix I I ℝ) :
    Matrix (I × I) (I × I) ℝ :=
  ∑ j, X j ⊗ₖ X j

def marginal {I J : Type*} [Fintype I] [Fintype J] (X : J → Matrix I I ℝ) :
    Matrix I I ℝ :=
  ∑ j, (X j).trace • X j

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem trace_reflected (X : J → Matrix I I ℝ) :
    (reflected X).trace = ∑ j, (X j).trace^2 := by
  simp only [reflected,trace_sum,trace_kronecker,pow_two]

theorem trace_marginal (X : J → Matrix I I ℝ) :
    (marginal X).trace = (reflected X).trace := by
  simp only [marginal,trace_sum,trace_smul,smul_eq_mul,trace_reflected,pow_two]

theorem reflected_trace_expansion (X : J → Matrix I I ℝ) (Y : K → Matrix I I ℝ)
    (B : Matrix I I ℝ) :
    (reflected X * reflected Y * (B ⊗ₖ B)).trace =
      ∑ p : J × K, (X p.1 * Y p.2 * B).trace^2 := by
  simp only [reflected,Matrix.sum_mul,Matrix.mul_sum,trace_sum,← mul_kronecker_mul,
    trace_kronecker,Fintype.sum_prod_type,pow_two]
  rw [Finset.sum_comm]

theorem marginal_trace_expansion (X : J → Matrix I I ℝ) (Y : K → Matrix I I ℝ)
    (B : Matrix I I ℝ) :
    (marginal X * marginal Y * B).trace =
      ∑ p : J × K, ((X p.1).trace * (Y p.2).trace) * (X p.1 * Y p.2 * B).trace := by
  simp only [marginal,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reflected_trace (X : J → Matrix I I ℝ) (Y : K → Matrix I I ℝ)
    (B : Matrix I I ℝ) (hx : (reflected X).trace = 1) (hy : (reflected Y).trace = 1) :
    ((marginal X * marginal Y * B).trace)^2 ≤
      (reflected X * reflected Y * (B ⊗ₖ B)).trace := by
  have hnorm :
      (∑ p : J × K, ((X p.1).trace * (Y p.2).trace)^2) = 1 := by
    calc
      _ = (∑ i, (X i).trace^2) * ∑ j, (Y j).trace^2 := by
        simp only [Fintype.sum_prod_type,mul_pow,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = 1 := by rw [← trace_reflected X,← trace_reflected Y,hx,hy,one_mul]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (J × K))
    (fun p => (X p.1).trace * (Y p.2).trace) (fun p => (X p.1 * Y p.2 * B).trace)
  rw [hnorm,one_mul] at h
  rw [marginal_trace_expansion,reflected_trace_expansion]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
