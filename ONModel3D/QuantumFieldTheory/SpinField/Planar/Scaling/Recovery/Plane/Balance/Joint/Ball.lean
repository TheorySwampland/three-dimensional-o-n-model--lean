module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Choi

/-! The finite test set for the two positive reshuffled trace duals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder

def ball (I : Type) [Fintype I] : Set (Matrix (D I) (D I) ℝ) :=
  {Z | 0 ≤ reshuffle Z ∧ (Zᵀ*Z).trace ≤ 1}

theorem zero_mem_ball (I : Type) [Fintype I] : (0 : Matrix (D I) (D I) ℝ) ∈ ball I := by
  change 0 ≤ reshuffle (0 : Matrix (D I) (D I) ℝ) ∧ ((0 : Matrix (D I) (D I) ℝ)ᵀ*0).trace ≤ 1
  simp only [reshuffle_zero,le_refl,true_and,Matrix.mul_zero,trace_zero,zero_le_one]

theorem ball_nonempty (I : Type) [Fintype I] : (ball I).Nonempty :=
  ⟨0,zero_mem_ball I⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
