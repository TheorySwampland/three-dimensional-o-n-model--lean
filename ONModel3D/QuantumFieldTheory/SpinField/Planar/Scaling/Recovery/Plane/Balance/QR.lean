module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Orthogonal triangularization of a real square matrix, including singular matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open scoped Matrix

theorem qr {I : Type*} [Fintype I] [LinearOrder I] (A : Matrix I I ℝ) :
    ∃ U : Matrix I I ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (Uᵀ * A).IsUpperTriangular := by
  let : LocallyFiniteOrderBot I :=
    LocallyFiniteOrderBot.ofIic I (fun i => Finset.univ.filter (· ≤ i)) (fun _ _ => by simp)
  let f : I → EuclideanSpace ℝ I := fun j => WithLp.toLp 2 (Aᵀ j)
  let b := EuclideanSpace.basisFun I ℝ
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis finrank_euclideanSpace f
  let U := b.toBasis.toMatrix q
  have h₁ : Uᵀ * U = 1 := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_conjTranspose_mul_self q
  have h₂ : U * Uᵀ = 1 := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_self_mul_conjTranspose q
  have hInv : Uᵀ = q.toBasis.toMatrix b := by
    calc
      Uᵀ = Uᵀ * (U * q.toBasis.toMatrix b) := by
        rw [show U * q.toBasis.toMatrix b = 1 from b.toBasis.toMatrix_mul_toMatrix_flip q.toBasis,
          mul_one]
      _ = q.toBasis.toMatrix b := by rw [← mul_assoc, h₁, one_mul]
  refine ⟨U, h₁, h₂, ?_⟩
  rw [hInv]
  change (q.toBasis.toMatrix (PiLp.basisFun 2 ℝ I) * A).IsUpperTriangular
  rw [PiLp.basis_toMatrix_basisFun_mul]
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular finrank_euclideanSpace f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
