module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test.Polar
import Mathlib.Tactic.NoncommRing

/-! The Hermitian part in the mirror comparison is bounded by the two polar moduli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem polar_moduli (X : Matrix I I ℝ) :
    ∃ U : Matrix I I ℝ, U * CFC.sqrt (Xᵀ * X) = X ∧
      Uᵀ * X = CFC.sqrt (Xᵀ * X) ∧ X * Uᵀ = CFC.sqrt (X * Xᵀ) := by
  let P := CFC.sqrt (Xᵀ * X)
  obtain ⟨U,_,hUP,hUX⟩ := polar X
  have hP : P.PosSemidef := (CFC.sqrt_nonneg (Xᵀ * X)).posSemidef
  have hPt : Pᵀ = P := by
    rw [← conjTranspose_eq_transpose_of_trivial P]
    exact hP.isHermitian.eq
  have hXt : P * Uᵀ = Xᵀ := by
    rw [← hPt,← transpose_mul]
    exact congrArg Matrix.transpose hUP
  have hQ : (X * Uᵀ).PosSemidef := by
    rw [← hUP]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same U
  refine ⟨U,hUP,hUX,(CFC.sqrt_unique ?_ hQ.nonneg).symm⟩
  calc
    (X * Uᵀ) * (X * Uᵀ) = X * (Uᵀ * X) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = X * (P * Uᵀ) := by rw [hUX,Matrix.mul_assoc]
    _ = X * Xᵀ := by rw [hXt]

theorem absolute (X : Matrix I I ℝ) :
    X + Xᵀ ≤ CFC.sqrt (Xᵀ * X) + CFC.sqrt (X * Xᵀ) := by
  let P := CFC.sqrt (Xᵀ * X)
  obtain ⟨U,hUP,_,hQ⟩ := polar_moduli X
  have hP : P.PosSemidef := (CFC.sqrt_nonneg (Xᵀ * X)).posSemidef
  have hPt : Pᵀ = P := by
    rw [← conjTranspose_eq_transpose_of_trivial P]
    exact hP.isHermitian.eq
  have hXt : P * Uᵀ = Xᵀ := by
    rw [← hPt,← transpose_mul]
    exact congrArg Matrix.transpose hUP
  apply Matrix.le_iff.mpr
  change (P + CFC.sqrt (X * Xᵀ) - (X + Xᵀ)).PosSemidef
  have he : (1-U) * P * (1-U)ᵀ = P + CFC.sqrt (X * Xᵀ) - (X + Xᵀ) := by
    rw [transpose_sub,transpose_one]
    calc
      (1-U) * P * (1-Uᵀ) = P + U * P * Uᵀ - (U * P + P * Uᵀ) := by noncomm_ring
      _ = _ := by rw [hXt,hUP,hQ]
  rw [← he]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same (1-U)

theorem nuclear_transpose (X : Matrix I I ℝ) : nuclear Xᵀ = nuclear X := by
  obtain ⟨U,_,hP,hQ⟩ := polar_moduli X
  rw [nuclear,nuclear,transpose_transpose,← hQ,trace_mul_comm,hP]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
