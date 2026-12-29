module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Partial

/-! A partial trace on both mirror halves traces each matrix in the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open UniqueCFT.Entropy (traceRight_apply)
open scoped Kronecker

/-- Group the retained coordinates before the discarded coordinates. -/
def paired (I J : Type*) : ((I × I) × (J × J)) ≃ ((I × J) × (I × J)) :=
  Equiv.prodProdProdComm I I J J

theorem paired_apply {I J : Type*} (a b : I) (c d : J) :
    paired I J ((a,b),(c,d)) = ((a,c),(b,d)) := rfl

theorem sndTrace_paired_reflected {I J L : Type*} [Fintype J] [Fintype L]
    (X : L → Matrix (I × J) (I × J) ℝ) :
    sndTrace ((reflected X).submatrix (paired I J) (paired I J)) =
      reflected (fun l => sndTrace (X l)) := by
  ext ⟨i,i'⟩ ⟨j,j'⟩
  simp only [sndTrace,traceRight_apply,submatrix_apply,paired,Equiv.prodProdProdComm_apply,
    reflected,Matrix.sum_apply,kronecker_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul_sum,Fintype.sum_prod_type]

theorem sndTrace_assoc {I J K : Type*} [Fintype J] [Fintype K]
    (A : Matrix ((I × J) × K) ((I × J) × K) ℝ) :
    sndTrace (sndTrace A) =
      sndTrace (A.submatrix (Equiv.prodAssoc I J K).symm (Equiv.prodAssoc I J K).symm) := by
  ext i j
  simp only [sndTrace,traceRight_apply,submatrix_apply,Fintype.sum_prod_type,Equiv.prodAssoc_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
