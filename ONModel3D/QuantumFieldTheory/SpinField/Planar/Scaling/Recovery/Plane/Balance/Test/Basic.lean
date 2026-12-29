module

public import Mathlib.Analysis.Matrix.Order

/-! The real trace norm is the trace of the positive square root
of the right Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

def nuclear (A : Matrix I I ℝ) : ℝ :=
  Matrix.trace (CFC.sqrt (Aᵀ * A))

theorem nuclear_nonneg (A : Matrix I I ℝ) : 0 ≤ nuclear A :=
  (CFC.sqrt_nonneg (Aᵀ * A)).posSemidef.trace_nonneg

theorem sqrt_gram (A : Matrix I I ℝ) :
    (CFC.sqrt (Aᵀ * A))ᵀ * CFC.sqrt (Aᵀ * A) = Aᵀ * A := by
  let P := CFC.sqrt (Aᵀ * A)
  have hP : P.PosSemidef := (CFC.sqrt_nonneg (Aᵀ * A)).posSemidef
  have hA : 0 ≤ Aᵀ * A := by
    rw [← conjTranspose_eq_transpose_of_trivial A]
    exact (posSemidef_conjTranspose_mul_self A).nonneg
  change Pᵀ * P = Aᵀ * A
  rw [← conjTranspose_eq_transpose_of_trivial P,hP.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
