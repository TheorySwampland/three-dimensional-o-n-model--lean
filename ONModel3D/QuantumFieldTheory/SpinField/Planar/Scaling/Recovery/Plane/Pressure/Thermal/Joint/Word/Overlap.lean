module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Trace

/-! Normalize real amplitude matrices and compare their overlap with the fidelity
of their Gram states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Matrix
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
open scoped MatrixOrder Matrix.Norms.L2Operator

section Rectangular

variable {X Y : Type} [Fintype X] [Fintype Y]

def normalize (A : Matrix X Y ℝ) : Matrix X Y ℝ :=
  (Real.sqrt (A*Aᵀ).trace)⁻¹ • A

theorem trace_cross_sq_le (A B : Matrix X Y ℝ) :
    (A*Bᵀ).trace^2 ≤ (A*Aᵀ).trace * (B*Bᵀ).trace := by
  simpa only [transpose_transpose] using trace_transpose_mul_sq_le Aᵀ Bᵀ

theorem normalized_gram (A : Matrix X Y ℝ) :
    normalize A * (normalize A)ᵀ = (A*Aᵀ).trace⁻¹ • (A*Aᵀ) := by
  have hA : 0 ≤ (A*Aᵀ).trace := by
    simpa only [transpose_transpose] using trace_transpose_mul_self_nonneg Aᵀ
  simp only [normalize,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [← _root_.mul_inv_rev,Real.mul_self_sqrt hA]

theorem trace_normalized_gram (A : Matrix X Y ℝ) (hA : 0 < (A*Aᵀ).trace) :
    (normalize A * (normalize A)ᵀ).trace = 1 := by
  rw [normalized_gram,trace_smul,smul_eq_mul,inv_mul_cancel₀ hA.ne']

theorem trace_normalized_cross (A B : Matrix X Y ℝ) :
    (normalize A * (normalize B)ᵀ).trace =
      (A*Bᵀ).trace / Real.sqrt ((A*Aᵀ).trace * (B*Bᵀ).trace) := by
  have hA : 0 ≤ (A*Aᵀ).trace := by
    simpa only [transpose_transpose] using trace_transpose_mul_self_nonneg Aᵀ
  simp only [normalize,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [Real.sqrt_mul hA,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

variable [DecidableEq X] [DecidableEq Y]

theorem normalized_overlap (A B : Matrix X Y ℝ) (hA : 0 < (A*Aᵀ).trace) (hB : 0 < (B*Bᵀ).trace) :
    |(A*Bᵀ).trace| / Real.sqrt ((A*Aᵀ).trace * (B*Bᵀ).trace) ≤
      Balance.fidelity (normalize A * (normalize A)ᵀ) (normalize B * (normalize B)ᵀ) := by
  have h := Balance.overlap (normalize A)ᵀ (normalize B)ᵀ
    (by simpa only [transpose_transpose] using trace_normalized_gram A hA)
    (by simpa only [transpose_transpose] using trace_normalized_gram B hB)
  rw [transpose_transpose,transpose_transpose,trace_normalized_cross,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

end Rectangular

variable {I J J' K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']

theorem openMat_fidelity (A : I × K → Matrix J J ℝ) (B : I × K → Matrix J' J' ℝ)
    (L g : ℕ) (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (hposA : 0 < ((mix A A)^(2*L+2*g)).trace) (hposB : 0 < ((mix B B)^(2*L+2*g)).trace) :
    |((mix A B)^(2*L+2*g)).trace| /
        Real.sqrt (((mix A A)^(2*L+2*g)).trace * ((mix B B)^(2*L+2*g)).trace) ≤
      Balance.fidelity (normalize (openMat A L g) * (normalize (openMat A L g))ᵀ)
        (normalize (openMat B L g) * (normalize (openMat B L g))ᵀ) := by
  have hAA := trace_openMat A A L g (mix_isHermitian hA hA)
  have hBB := trace_openMat B B L g (mix_isHermitian hB hB)
  have hAB := trace_openMat A B L g (mix_isHermitian hA hB)
  simpa only [hAA,hBB,hAB] using
    normalized_overlap (openMat A L g) (openMat B L g) (hAA ▸ hposA) (hBB ▸ hposB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
