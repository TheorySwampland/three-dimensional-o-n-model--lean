module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity

/-! Positive contractions on the two time ends of an open panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


variable {I J K U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U]
    (V : Matrix U (D I × K) ℝ) (W : Matrix U (D J × K) ℝ)

def UnitEnd (A : Matrix I I ℝ) : Prop := 0 ≤ A ∧ (Aᵀ*A).trace ≤ 1

def piece (A B : Matrix I I ℝ) :=
  V * ((A ⊗ₖ B) ⊗ₖ (1 : Matrix K K ℝ)) * Vᵀ

def Bound (b : ℝ) : Prop :=
  ∀ (A B : Matrix I I ℝ) (C D' : Matrix J J ℝ), UnitEnd A → UnitEnd B →
    UnitEnd C → UnitEnd D' → fidelity (piece V A B) (piece W C D') ≤ b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
