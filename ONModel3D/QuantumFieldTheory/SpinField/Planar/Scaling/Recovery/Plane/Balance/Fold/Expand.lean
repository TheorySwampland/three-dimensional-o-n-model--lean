module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Expansion

/-! Synchronized partial traces preserve the cost of a reflected expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

/-- Arrange the two copies so that each retained coordinate is next to its discarded partner. -/
def opened {I J : Type} (P : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ) :
    Matrix ((I × J) × (I × J)) ((I × J) × (I × J)) ℝ :=
  P.submatrix (paired I J).symm (paired I J).symm

theorem Expansion.reduce {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {c : ℝ} {P : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ}
    (h : Expansion (opened P) c) : Expansion (sndTrace P) c := by
  obtain ⟨L,hL,X,hX,hCost⟩ := h
  have hPair : (opened P).submatrix (paired I J) (paired I J) = P := by
    ext i j
    simp only [opened,submatrix_apply,Equiv.symm_apply_apply]
  refine ⟨L,hL,fun l => sndTrace (X l),?_,?_⟩
  · rw [← hPair,hX]
    exact sndTrace_paired_reflected X
  · exact (Finset.sum_le_sum fun l _ => sndTrace_nuclear (X l)).trans hCost

/-- Right-associate three tensor factors. -/
def regroup {I J K : Type} (P : Matrix ((I × J) × K) ((I × J) × K) ℝ) :
    Matrix (I × (J × K)) (I × (J × K)) ℝ :=
  P.submatrix (Equiv.prodAssoc I J K).symm (Equiv.prodAssoc I J K).symm

theorem sndTrace_regroup {I J K : Type} [Fintype J] [Fintype K]
    (P : Matrix ((I × J) × K) ((I × J) × K) ℝ) :
    sndTrace (regroup P) = sndTrace (sndTrace P) :=
  (sndTrace_assoc P).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
