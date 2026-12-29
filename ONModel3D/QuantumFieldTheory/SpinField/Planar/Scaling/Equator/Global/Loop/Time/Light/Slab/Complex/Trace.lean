module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Complex.Cut
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Complex.BigOperators

/-! # Trace bounds for the complexified empty interval -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem trace_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E T.toLinearMap = ∑ j, b.repr (T (b j)) j := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    b.coe_toBasis, b.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]

variable [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive)

/-- The real trace of the integer transfer power is the sum of the powered eigenvalues. -/
theorem trace_pow_re (n : ℕ) :
    (LinearMap.trace ℂ E (A^n).toLinearMap).re =
      ∑ j : Fin (Module.finrank ℂ E), hp.toLinearMap.isSymmetric.eigenvalues rfl j ^ n := by
  let b := hp.toLinearMap.isSymmetric.eigenvectorBasis rfl
  let a := hp.toLinearMap.isSymmetric.eigenvalues rfl
  rw [trace_basis b, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : b.repr ((A^n) (b j)) j = (a j : ℂ)^n * b.repr (b j) j :=
    pow_coord A hp n (b j) j
  rw [h, b.repr_apply_apply, b.inner_eq_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

variable [CompleteSpace E]

/-- Reserving (n) units of the real part of the interval bounds the trace by
the heat trace at (n), times the norm of the inserted operator. -/
theorem cut_trace_bound (hA : ‖A‖ ≤ 1) {n : ℕ} {z : ℂ} (hz : (n : ℝ) ≤ z.re)
    (X : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E (cut A hp z * X).toLinearMap‖ ≤
      (LinearMap.trace ℂ E (A^n).toLinearMap).re * ‖X‖ := by
  let b := hp.toLinearMap.isSymmetric.eigenvectorBasis rfl
  let a := hp.toLinearMap.isSymmetric.eigenvalues rfl
  rw [trace_basis b, trace_pow_re A hp n, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hcut : b.repr ((cut A hp z * X) (b j)) j =
      cutPower (a j) z * b.repr (X (b j)) j := cut_coord A hp z (X (b j)) j
  rw [hcut, norm_mul]
  have hcoeff : ‖b.repr (X (b j)) j‖ ≤ ‖X‖ := by
    rw [b.repr_apply_apply]
    calc
      _ ≤ ‖b j‖ * ‖X (b j)‖ := norm_inner_le_norm _ _
      _ = ‖X (b j)‖ := by rw [b.norm_eq_one, one_mul]
      _ ≤ ‖X‖ * ‖b j‖ := X.le_opNorm _
      _ = ‖X‖ := by rw [b.norm_eq_one, mul_one]
  have ha : a j ∈ Set.Icc 0 1 := eigenvalue_mem A hp hA j
  exact mul_le_mul (cutPower_norm_le ha hz) hcoeff (norm_nonneg _) (pow_nonneg ha.1 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
