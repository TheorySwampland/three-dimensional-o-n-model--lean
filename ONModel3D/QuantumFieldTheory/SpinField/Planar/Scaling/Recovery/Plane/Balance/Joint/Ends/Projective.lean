module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Holder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Mass

/-! Unit end tests preserve the nuclear cost of finite separated overlaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {A B : Matrix I I ℝ} {C D' : Matrix J J ℝ}

theorem projective_le (hA : UnitEnd A) (hB : UnitEnd B) (hC : UnitEnd C) (hD : UnitEnd D')
    {X Y : Matrix I J ℝ} (hX : (Xᵀ * X).trace ≤ 1) (hY : (Yᵀ * Y).trace ≤ 1)
    (Z : Matrix K K ℝ) :
    mass (((CFC.sqrt A ⊗ₖ CFC.sqrt B) ⊗ₖ (1 : Matrix K K ℝ)) *
      ((X ⊗ₖ Y) ⊗ₖ Z) * ((CFC.sqrt C ⊗ₖ CFC.sqrt D') ⊗ₖ (1 : Matrix K K ℝ))) ≤ nuclear Z := by
  have hAC := sandwich_le_one hA.1 hC.1 hA.2 hC.2 hX
  have hBD := sandwich_le_one hB.1 hD.1 hB.2 hD.2 hY
  change _ ≤ mass Z
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,mass_kron]
  exact mul_le_of_le_one_left (mass_nonneg Z)
    ((mul_le_of_le_one_left (mass_nonneg (CFC.sqrt B * Y * CFC.sqrt D')) hAC).trans hBD)

theorem projective_sum_le {L : Type*} [Fintype L]
    (hA : UnitEnd A) (hB : UnitEnd B) (hC : UnitEnd C) (hD : UnitEnd D')
    {X Y : L → Matrix I J ℝ} (hX : ∀ l, ((X l)ᵀ * X l).trace ≤ 1)
    (hY : ∀ l, ((Y l)ᵀ * Y l).trace ≤ 1) (Z : L → Matrix K K ℝ) :
    mass (((CFC.sqrt A ⊗ₖ CFC.sqrt B) ⊗ₖ (1 : Matrix K K ℝ)) *
      (∑ l, (X l ⊗ₖ Y l) ⊗ₖ Z l) * ((CFC.sqrt C ⊗ₖ CFC.sqrt D') ⊗ₖ (1 : Matrix K K ℝ))) ≤
      ∑ l, nuclear (Z l) := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact (mass_sum_le _).trans (Finset.sum_le_sum fun l _ =>
    projective_le hA hB hC hD (hX l) (hY l) (Z l))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
