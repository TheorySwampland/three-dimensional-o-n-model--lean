module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import Mathlib.Tactic.Linarith

/-! Fidelity of two real states is at most one. A maximizing trace
test is a contraction, and its action on a Gram factor decreases
the total square of that factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}

theorem fidelity_le_one (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hPt : P.trace = 1) (hQt : Q.trace = 1) : fidelity P Q ≤ 1 := by
  let S := CFC.sqrt P
  let T := CFC.sqrt Q
  obtain ⟨U,hU,hEq⟩ := trace_attain (S*T)
  let X := U*S
  have hU' : (1 - Uᵀ*U).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial U,← Matrix.le_iff]
    exact (gram_le_one_iff U).mpr hU
  have hS : S*S = P := CFC.sqrt_mul_sqrt_self P hp
  have hT : T*T = Q := CFC.sqrt_mul_sqrt_self Q hq
  have hXX : (Xᵀ*X).trace ≤ 1 := by
    have ha := (hU'.conjTranspose_mul_mul_same S).trace_nonneg
    change 0 ≤ (Sᴴ * (1 - Uᵀ * U) * S).trace at ha
    rw [conjTranspose_eq_transpose_of_trivial S,sqrt_symmetric,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_one,hS,trace_sub,hPt] at ha
    apply sub_nonneg.mp
    simpa only [X,S,transpose_mul,sqrt_symmetric,Matrix.mul_assoc] using ha
  have hTX : (Tᵀ*X).trace = (S*T*U).trace := by
    rw [sqrt_symmetric]
    exact (trace_mul_cycle' T U S).trans (congrArg Matrix.trace (Matrix.mul_assoc S T U).symm)
  have hXT : (Xᵀ*T).trace = (S*T*U).trace := by
    rw [← trace_transpose (Xᵀ*T),transpose_mul,transpose_transpose]
    exact hTX
  have hpos := (posSemidef_conjTranspose_mul_self (X-T)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,hXT,hTX,sqrt_symmetric,hT,hQt,hEq] at hpos
  change nuclear (S*T) ≤ 1
  linarith only [hpos,hXX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
