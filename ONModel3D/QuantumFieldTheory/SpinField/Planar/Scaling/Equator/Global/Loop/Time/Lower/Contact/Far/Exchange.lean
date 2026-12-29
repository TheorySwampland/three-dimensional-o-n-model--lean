module

public import UniqueCFT.Entropy.Mutual.Definition

/-! Exchange the right coordinates of two copies of a planar record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix UniqueCFT.Entropy
open scoped Kronecker

/-- Exchange the two right coordinates while leaving both left coordinates fixed. -/
@[expose] def exchange (I J : Type*) : (I × J) × (I × J) ≃ (I × J) × (I × J) where
  toFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  left_inv := by rintro ⟨⟨i,j⟩,⟨i',j'⟩⟩; rfl
  right_inv := by rintro ⟨⟨i,j⟩,⟨i',j'⟩⟩; rfl

@[simp] theorem exchange_symm {I J : Type*} : (exchange I J).symm = exchange I J := Equiv.ext fun _ => rfl

@[simp] theorem exchange_apply {I J : Type*} (x : (I × J) × (I × J)) :
    exchange I J x = ((x.1.1,x.2.2),(x.2.1,x.1.2)) := rfl

variable {I J : Type*} [Fintype I] [Fintype J]

theorem exchange_product (ρ : Matrix (I × J) (I × J) ℝ) :
    Matrix.reindex (exchange I J) (exchange I J) (Mutual.product ρ ⊗ₖ Mutual.product ρ) =
      Mutual.product ρ ⊗ₖ Mutual.product ρ := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨i',j'⟩,⟨k',l'⟩⟩
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,exchange_symm,Mutual.product,
    exchange_apply,kroneckerMap_apply]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
