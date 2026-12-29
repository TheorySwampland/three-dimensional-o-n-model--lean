module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Complement
import Mathlib.Data.Matrix.Basis

/-! Commuting with each visible leg leaves an operator on the unused finite labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix UniqueCFT.Entropy Light.Wave
open scoped Kronecker

private theorem commute_rows {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {Z : Space (I × J) K →L[ℂ] Space (I × J) K}
    (hwest : ∀ X : Matrix I I ℂ, Commute Z (west J K X))
    (heast : ∀ Y : Matrix J J ℂ, Commute Z (east I K Y))
    (M : Matrix (I × J) (I × J) ℂ) : Commute Z (rows K M) := by
  let R : Matrix (I × J) (I × J) ℂ →ₗ[ℂ] (Space (I × J) K →L[ℂ] Space (I × J) K) :=
    { toFun := rows K
      map_add' := by intro X Y; simp only [rows,add_kronecker,map_add]
      map_smul' := by intro c X; simp only [rows,smul_kronecker,map_smul,RingHom.id_apply] }
  have hKronecker (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
      rows K (X ⊗ₖ Y) = west J K X * east I K Y := by
    simp only [west,east,rows,← map_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hSingle (i j : I × J) (a : ℂ) : Commute Z (R (single i j a)) := by
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    change Commute Z (rows K (single (i,k) (j,l) a))
    have he : single (i,k) (j,l) a = single i j a ⊗ₖ single k l (1 : ℂ) := by
      ext ⟨x,y⟩ ⟨u,v⟩
      simp only [single_apply,kroneckerMap_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [he,hKronecker]
    exact (hwest _).mul_right (heast _)
  change Commute Z (R M)
  rw [matrix_eq_sum_single M,map_sum]
  change Z * _ = _ * Z
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact (hSingle i j (M i j)).eq

private theorem permute_rows {α : Type*} [DecidableEq α] {s t U : Finset α}
    (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (X : Matrix (UniqueCFT.Entropy.Pattern (s ∪ t)) (UniqueCFT.Entropy.Pattern (s ∪ t)) ℂ) :
    (permute hd hu).conjStarAlgEquiv
      (rows (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) (X.submatrix (split hd rfl).symm (split hd rfl).symm)) =
      onRegion hu X := by
  rw [permute,rows,conjugate_reindex,onRegion]
  congr 1
  ext p q
  have hfirst (v : UniqueCFT.Entropy.Pattern U) : (pattern hd hu v).1 = split hd rfl (restrictBits hu v) := rfl
  simp only [submatrix_apply,of_apply,kroneckerMap_apply,hfirst,Equiv.symm_apply_apply]
  rfl

theorem complement {α : Type*} [DecidableEq α] {s t U : Finset α}
    (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    {Z : Space (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) →L[ℂ]
      Space (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t)))}
    (hwest : ∀ X : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ,
      Commute Z (west (UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) X))
    (heast : ∀ Y : Matrix (UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern t) ℂ,
      Commute Z (east (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) Y)) :
    ∃ z : Matrix (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) ℂ,
      (permute hd hu).conjStarAlgEquiv Z = onRegion Finset.sdiff_subset z := by
  apply Light.Recover.complement hu
  intro X
  rw [← permute_rows hd hu X]
  exact (commute_rows hwest heast _).map (permute hd hu).conjStarAlgEquiv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
