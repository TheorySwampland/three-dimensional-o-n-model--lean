module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Block

/-! Express the registered amplitude matrices in terms of their quantum blocks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B I J U V : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
private theorem record_tensor_entry (u : U) (v : V) (L : Matrix A I ℝ) (R : Matrix B J ℝ)
    (x : (A × U) × (B × V)) (i : I × J) :
    (recordMatrix u L ⊗ₖ recordMatrix v R) x i =
      if x.1.2 = u ∧ x.2.2 = v then (L ⊗ₖ R) (x.1.1,x.2.1) i else 0 := by
  simp only [kroneckerMap_apply, recordMatrix, Matrix.of_apply, register, col_apply]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] in
theorem registeredBlocks_eq_block (L : U → Matrix A I ℝ) (R : V → Matrix B J ℝ)
    (H : U × V → Matrix (I × J) (I × J) ℝ) :
    registeredBlocks L R H =
      Redraw.block fun uv => (L uv.1 ⊗ₖ R uv.2) * H uv * (L uv.1 ⊗ₖ R uv.2)ᵀ := by
  ext ⟨⟨x,u⟩,⟨y,v⟩⟩ ⟨⟨x',u'⟩,⟨y',v'⟩⟩
  rw [Redraw.block_apply]
  simp only [registeredBlocks, Matrix.sum_apply]
  have he (s : U) (t : V) :
      ((recordMatrix s (L s) ⊗ₖ recordMatrix t (R t)) * H (s,t) *
        (recordMatrix s (L s) ⊗ₖ recordMatrix t (R t))ᵀ) ((x,u),(y,v)) ((x',u'),(y',v')) =
        if (u = s ∧ v = t) ∧ (u' = s ∧ v' = t) then
          ((L s ⊗ₖ R t) * H (s,t) * (L s ⊗ₖ R t)ᵀ) (x,y) (x',y') else 0 := by
    simp only [Matrix.mul_apply, transpose_apply, record_tensor_entry]
    by_cases h₁ : u = s ∧ v = t <;> by_cases h₂ : u' = s ∧ v' = t <;> simp [h₁,h₂]
  simp_rw [he]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [eq_comm]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
