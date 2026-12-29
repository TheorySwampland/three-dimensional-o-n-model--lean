module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Projective

/-! A separated expansion of the actual overlap bounds every end test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped Kronecker

variable {I J K U L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U]

theorem bound_of_expansion (V : Matrix U (D I × K) ℝ) (W : Matrix U (D J × K) ℝ)
    (X Y : L → Matrix I J ℝ) (Z : L → Matrix K K ℝ)
    (hcross : Vᵀ * W = ∑ l, (X l ⊗ₖ Y l) ⊗ₖ Z l)
    (hX : ∀ l, ((X l)ᵀ * X l).trace ≤ 1) (hY : ∀ l, ((Y l)ᵀ * Y l).trace ≤ 1) :
    Bound V W (∑ l, nuclear (Z l)) := by
  intro A B C D' hA hB hC hD
  rw [cross V W hA hB hC hD,hcross]
  exact projective_sum_le hA hB hC hD hX hY Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
