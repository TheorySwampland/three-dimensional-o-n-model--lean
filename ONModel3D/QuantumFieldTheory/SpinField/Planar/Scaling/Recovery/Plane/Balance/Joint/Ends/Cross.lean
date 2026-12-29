module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram

/-! The two positive time ends turn panel fidelity into the trace
norm of a common rectangular crossing with square-root end factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J K U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U]

private def endRoot (K : Type) [Fintype K] [DecidableEq K] (A B : Matrix I I ℝ) :
    Matrix (D I × K) (D I × K) ℝ :=
  (CFC.sqrt A ⊗ₖ CFC.sqrt B) ⊗ₖ (1 : Matrix K K ℝ)

private theorem sqrt_end {A B : Matrix I I ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CFC.sqrt ((A ⊗ₖ B) ⊗ₖ (1 : Matrix K K ℝ)) = endRoot K A B := by
  rw [sqrt_kron (kron_nonneg hA hB) zero_le_one,sqrt_kron hA hB,CFC.sqrt_one]
  rfl

omit [Fintype U] [DecidableEq U] in
private theorem piece_gram (V : Matrix U (D I × K) ℝ) {A B : Matrix I I ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (endRoot K A B * Vᵀ)ᵀ * (endRoot K A B * Vᵀ) = piece V A B := by
  let C := (A ⊗ₖ B) ⊗ₖ (1 : Matrix K K ℝ)
  have hc : 0 ≤ C := kron_nonneg (kron_nonneg hA hB) zero_le_one
  have he : CFC.sqrt C = endRoot K A B := sqrt_end hA hB
  rw [← he,transpose_mul,transpose_transpose,sqrt_symmetric]
  calc
    _ = V*(CFC.sqrt C*CFC.sqrt C)*Vᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self _ hc]; rfl

theorem cross (V : Matrix U (D I × K) ℝ) (W : Matrix U (D J × K) ℝ)
    {A B : Matrix I I ℝ} {C D' : Matrix J J ℝ}
    (hA : UnitEnd A) (hB : UnitEnd B) (hC : UnitEnd C) (hD : UnitEnd D') :
    fidelity (piece V A B) (piece W C D') =
      mass (((CFC.sqrt A ⊗ₖ CFC.sqrt B) ⊗ₖ (1 : Matrix K K ℝ)) * (Vᵀ * W) *
        ((CFC.sqrt C ⊗ₖ CFC.sqrt D') ⊗ₖ (1 : Matrix K K ℝ))) := by
  rw [← piece_gram V hA.1 hB.1,← piece_gram W hC.1 hD.1,fidelity_cross,
    transpose_mul,transpose_transpose]
  have ht : (endRoot K C D')ᵀ = endRoot K C D' := by
    rw [← sqrt_end hC.1 hD.1,sqrt_symmetric]
  rw [ht]
  simp only [endRoot,Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
