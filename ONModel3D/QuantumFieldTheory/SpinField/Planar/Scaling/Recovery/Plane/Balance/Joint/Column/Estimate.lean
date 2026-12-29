module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Holder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import Mathlib.Tactic.NormNum

/-! Two Hilbert–Schmidt factors and a contraction have joint mass at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B C : Matrix I I ℝ}

theorem norm_le_one_of_trace (hA : (Aᵀ * A).trace ≤ 1) : ‖A‖ ≤ 1 := by
  have htop : Schatten.top A ≤ 1 :=
    (Schatten.top_le_norm (p := 2) (by norm_num) A).trans (norm_two_le_one hA)
  apply (gram_le_one_iff A).mp
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.le_iff]
  simpa only [one_pow,one_smul,Schatten.Below] using (Schatten.top_le_iff zero_le_one A).mp htop

theorem trace_mul_le_one (hA : (Aᵀ * A).trace ≤ 1) (hB : ‖B‖ ≤ 1) :
    ((A*B)ᵀ * (A*B)).trace ≤ 1 := by
  have hs : Schatten.norm 2 (A*B) ≤ 1 :=
    (Schatten.norm_mul_top_le (p := 2) (by norm_num) A B).trans
      ((mul_le_of_le_one_right (Schatten.norm_nonneg _ _) (top_le_one hB)).trans
        (norm_two_le_one hA))
  simpa only [norm_two_sq_trace,one_pow] using
    pow_le_pow_left₀ (Schatten.norm_nonneg _ _) hs 2

theorem mass_mul_mul_le_one (hA : (Aᵀ * A).trace ≤ 1) (hB : (Bᵀ * B).trace ≤ 1) (hC : ‖C‖ ≤ 1) :
    mass (A * (B*C)) ≤ 1 := by
  have h₁ : Real.sqrt ((Aᵀ * A).trace) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA
  have h₂ : Real.sqrt (((B*C)ᵀ * (B*C)).trace) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (trace_mul_le_one hB hC)
  calc
    _ ≤ Real.sqrt ((Aᵀ * A).trace) * Real.sqrt (((B*C)ᵀ * (B*C)).trace) := by
      simpa only [transpose_transpose,trace_mul_comm (B*C) (B*C)ᵀ] using mass_pair Aᵀ (B*C)
    _ ≤ 1 := (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
