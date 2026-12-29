module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Holder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Trace
import Mathlib.Tactic.NormNum

/-! Rectangular products of Hilbert–Schmidt factors satisfy the
trace norm Cauchy–Schwarz inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit
open scoped Matrix.Norms.L2Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J]

theorem mass_pair (A : Matrix K I ℝ) (B : Matrix K J ℝ) :
    mass (Aᵀ*B) ≤ Real.sqrt ((A*Aᵀ).trace) * Real.sqrt ((B*Bᵀ).trace) := by
  obtain ⟨Z,hZ,he⟩ := mass_attain (Aᵀ*B)
  let X := B*Z
  have hnorm : Schatten.norm 2 X ≤ Schatten.norm 2 B := by
    exact (Schatten.norm_mul_top_le (p := 2) (by norm_num) B Z).trans
      (mul_le_of_le_one_right (Schatten.norm_nonneg _ _) (top_le_one hZ))
  have hX : (Xᵀ*X).trace ≤ (B*Bᵀ).trace := by
    have h := pow_le_pow_left₀ (Schatten.norm_nonneg _ _) hnorm 2
    rw [norm_two_sq_trace,norm_two_sq_trace,trace_mul_comm Bᵀ B] at h
    exact h
  have hA : 0 ≤ (A*Aᵀ).trace := by
    rw [trace_mul_comm A Aᵀ]
    exact Schatten.trace_transpose_mul_self_nonneg A
  have hB : 0 ≤ (B*Bᵀ).trace := by
    rw [trace_mul_comm B Bᵀ]
    exact Schatten.trace_transpose_mul_self_nonneg B
  have h := Schatten.trace_transpose_mul_sq_le A X
  rw [trace_mul_comm Aᵀ A] at h
  have hsq : (Aᵀ*X).trace ^ 2 ≤ (A*Aᵀ).trace * (B*Bᵀ).trace :=
    h.trans (mul_le_mul_of_nonneg_left hX hA)
  have hb : |(Aᵀ*X).trace| ≤ Real.sqrt ((A*Aᵀ).trace) * Real.sqrt ((B*Bᵀ).trace) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rwa [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  rw [← he,Matrix.mul_assoc]
  exact (le_abs_self _).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
