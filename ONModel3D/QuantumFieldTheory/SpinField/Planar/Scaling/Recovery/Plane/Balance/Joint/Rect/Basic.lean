module

public import Mathlib.Analysis.Matrix.Order

/-! The trace norm of a real rectangular matrix is the trace of
the positive square root of its right Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def mass (A : Matrix I J ℝ) : ℝ :=
  Matrix.trace (CFC.sqrt (Aᵀ*A))

theorem mass_nonneg (A : Matrix I J ℝ) : 0 ≤ mass A :=
  (CFC.sqrt_nonneg (Aᵀ*A)).posSemidef.trace_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
