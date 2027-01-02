module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The designated power series inverse is the nonsingular matrix inverse,
including its zero convention on nonunits. Orthogonal conjugation thus
commutes with the inverse at every matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open WordJet PowerSeries
open scoped Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem scalar_inverse (z : Direction) : z⁻¹ = Ring.inverse z := by
  by_cases h : constantCoeff z = 0
  · have hu : ¬ IsUnit z := by rw [PowerSeries.isUnit_iff_constantCoeff,h]; exact not_isUnit_zero
    rw [PowerSeries.inv_eq_zero.mpr h,Ring.inverse_non_unit _ hu]
  have hu : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  exact left_inv_eq_right_inv (PowerSeries.inv_mul_cancel z h) (Ring.mul_inverse_cancel z hu)

theorem matrix_inverse (M : Matrix κ κ Direction) : Arm.inverse M = M⁻¹ := by
  rw [Arm.inverse,scalar_inverse,Matrix.inv_def]

theorem conjugate_inverse {T : Matrix κ κ Direction} (h : T * Tᵀ = 1)
    (M : Matrix κ κ Direction) :
    Arm.inverse (Tᵀ * M * T) = Tᵀ * Arm.inverse M * T := by
  rw [matrix_inverse,matrix_inverse,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv h,Matrix.inv_eq_right_inv h,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
