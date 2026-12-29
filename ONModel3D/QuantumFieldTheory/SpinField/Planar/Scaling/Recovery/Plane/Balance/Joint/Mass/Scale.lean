module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport

/-! Rectangular trace mass is homogeneous and multiplicative on tensor
products, including finite spaces with an empty index type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem gram_nonneg (X : Matrix I J ℝ) : 0 ≤ Xᵀ * X := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self X).nonneg

theorem mass_kron {K L : Type*} [Fintype K] [Fintype L] [DecidableEq L]
    (X : Matrix I J ℝ) (Y : Matrix K L ℝ) :
    mass (X ⊗ₖ Y) = mass X * mass Y := by
  simp only [mass,← kroneckerMap_transpose,← mul_kronecker_mul,
    sqrt_kron (gram_nonneg X) (gram_nonneg Y),trace_kronecker]

theorem mass_smul (a : ℝ) (X : Matrix I J ℝ) :
    mass (a • X) = |a| * mass X := by
  simp only [mass,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [sqrt_scale (gram_nonneg X) (mul_self_nonneg a),Real.sqrt_mul_self_eq_abs,
    trace_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
