module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fold.Expand

/-! Matrix weights commute with the relabelings used to open a reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped Kronecker MatrixOrder

variable {I J : Type}

/-- Relabel rows and columns by the same permutation. -/
def permute (e : I ≃ I) (P : Matrix I I ℝ) : Matrix I I ℝ :=
  P.submatrix e e

theorem permute_mul [Fintype I] (e : I ≃ I) (P Q : Matrix I I ℝ) :
    permute e (P * Q) = permute e P * permute e Q :=
  (submatrix_mul_equiv P Q e e e).symm

theorem permute_smul (e : I ≃ I) (a : ℝ) (P : Matrix I I ℝ) :
    permute e (a • P) = a • permute e P :=
  rfl

theorem trace_permute [Fintype I] (e : I ≃ I) (P : Matrix I I ℝ) :
    (permute e P).trace = P.trace :=
  e.sum_comp (fun i => P i i)

theorem permute_nonneg (e : I ≃ I) {P : Matrix I I ℝ} (hP : 0 ≤ P) : 0 ≤ permute e P :=
  (hP.posSemidef.submatrix e).nonneg

theorem permute_kron (e : I ≃ I) (f : J ≃ J) (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    permute (e.prodCongr f) (A ⊗ₖ B) = permute e A ⊗ₖ permute f B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rfl

theorem sndTrace_permute [Fintype J] (e : I ≃ I) (f : J ≃ J) (P : Matrix (I × J) (I × J) ℝ) :
    sndTrace (permute (e.prodCongr f) P) = permute e (sndTrace P) := by
  ext i j
  exact f.sum_comp (fun k => P (e i,k) (e j,k))

theorem opened_kron (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    opened ((A ⊗ₖ A) ⊗ₖ (B ⊗ₖ B)) = (A ⊗ₖ B) ⊗ₖ (A ⊗ₖ B) := by
  ext ⟨⟨i,k⟩,⟨i',k'⟩⟩ ⟨⟨j,l⟩,⟨j',l'⟩⟩
  exact mul_mul_mul_comm (A i j) (A i' j') (B k l) (B k' l')

theorem opened_mul [Fintype I] [Fintype J]
    (P Q : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ) :
    opened (P * Q) = opened P * opened Q :=
  (submatrix_mul_equiv P Q _ (paired I J).symm _).symm

theorem opened_smul (a : ℝ) (P : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ) :
    opened (a • P) = a • opened P :=
  rfl

theorem trace_opened [Fintype I] [Fintype J]
    (P : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ) :
    (opened P).trace = P.trace :=
  (paired I J).symm.sum_comp (fun i => P i i)

theorem opened_nonneg {P : Matrix ((I × I) × (J × J)) ((I × I) × (J × J)) ℝ} (hP : 0 ≤ P) :
    0 ≤ opened P :=
  (hP.posSemidef.submatrix (paired I J).symm).nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
