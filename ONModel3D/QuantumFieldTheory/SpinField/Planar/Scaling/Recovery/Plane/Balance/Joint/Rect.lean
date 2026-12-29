module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test

/-! Rectangular trace duality and fidelity of crossed real Gram factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem transpose_contraction {A : Matrix I J ℝ} (hA : ‖A‖ ≤ 1) :
    ‖Aᵀ‖ ≤ 1 := by
  rwa [← conjTranspose_eq_transpose_of_trivial A,l2_opNorm_conjTranspose]

theorem mass_test (A : Matrix I J ℝ) (B : Matrix J I ℝ) (hB : ‖B‖ ≤ 1) :
    |(A*B).trace| ≤ mass A := by
  obtain ⟨X,hX,hXA⟩ := rectangular_polar A
  have hBX : ‖B*X‖ ≤ 1 :=
    (l2_opNorm_mul B X).trans ((mul_le_of_le_one_left (norm_nonneg X) hB).trans hX)
  unfold mass
  conv_lhs => rw [← hXA,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  exact positive_trace_test (CFC.sqrt_nonneg (Aᵀ*A)).posSemidef hBX

theorem mass_attain (A : Matrix I J ℝ) :
    ∃ B : Matrix J I ℝ, ‖B‖ ≤ 1 ∧ (A*B).trace = mass A := by
  obtain ⟨X,hX,hXA⟩ := rectangular_polar A
  refine ⟨Xᵀ,transpose_contraction hX,?_⟩
  rw [trace_mul_comm,rectangular_polar_back A X hX hXA,mass]

variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

private theorem mass_mul_contractions (A : Matrix J K ℝ)
    {X : Matrix I J ℝ} {Y : Matrix K L ℝ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    mass (X*A*Y) ≤ mass A := by
  obtain ⟨W,hW,he⟩ := mass_attain (X*A*Y)
  have hYW : ‖Y*W‖ ≤ 1 :=
    (l2_opNorm_mul Y W).trans ((mul_le_of_le_one_left (norm_nonneg W) hY).trans hW)
  have hYWX : ‖Y*W*X‖ ≤ 1 :=
    (l2_opNorm_mul (Y*W) X).trans ((mul_le_of_le_one_left (norm_nonneg X) hYW).trans hX)
  have htrace : ((X*A*Y)*W).trace = (A*(Y*W*X)).trace := by
    rw [Matrix.mul_assoc X A Y,Matrix.mul_assoc X,trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  rw [← he,htrace]
  exact (le_abs_self _).trans (mass_test A (Y*W*X) hYWX)

theorem fidelity_cross (A : Matrix I K ℝ) (B : Matrix J K ℝ) :
    fidelity (Aᵀ*A) (Bᵀ*B) = mass (A*Bᵀ) := by
  let S := CFC.sqrt (Aᵀ*A)
  let T := CFC.sqrt (Bᵀ*B)
  obtain ⟨X,hX,hXA⟩ := rectangular_polar A
  obtain ⟨Y,hY,hYB⟩ := rectangular_polar B
  have hx := rectangular_polar_back A X hX hXA
  have hy := rectangular_polar_back B Y hY hYB
  have hBt : T*Yᵀ = Bᵀ := by
    simpa only [transpose_mul,sqrt_symmetric] using congrArg Matrix.transpose hYB
  have hB' : Bᵀ*Y = T := by
    simpa only [transpose_mul,transpose_transpose,sqrt_symmetric] using congrArg Matrix.transpose hy
  have hAB : X*(S*T)*Yᵀ = A*Bᵀ := calc
    _ = (X*S)*(T*Yᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hXA,hBt]
  have hST : Xᵀ*(A*Bᵀ)*Y = S*T := calc
    _ = (Xᵀ*A)*(Bᵀ*Y) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hx,hB']
  change mass (S*T) = mass (A*Bᵀ)
  exact le_antisymm (hST ▸ mass_mul_contractions (A*Bᵀ) (transpose_contraction hX) hY)
    (hAB ▸ mass_mul_contractions (S*T) hX (transpose_contraction hY))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
