module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Eigen
import Mathlib.Tactic

/-! Diagonalize the compressed orthogonal matrix in complex transverse coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

open scoped InnerProductSpace ComplexConjugate

theorem W_apply (g : H N) (i j : Axis N) : W g i j = (g.val.val i.val j.val : ℂ) := rfl

theorem W_unitary (g : H N) : (W g)ᴴ * W g = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin N, (g.val.val k i.val : ℂ) * g.val.val k j.val := by
      refine Fintype.sum_of_injective (fun k : Axis N => k.val) Subtype.val_injective
        _ _ ?_ (fun k => ?_)
      · intro k hk
        have hk₀ : k = 0 := by
          by_contra hn
          exact hk ⟨⟨k, Fin.pos_iff_ne_zero.mpr hn⟩, rfl⟩
        rw [hk₀, row_zero, ite_eq_right i.property.ne', Complex.ofReal_zero, zero_mul]
      · simp [Matrix.conjTranspose_apply, W_apply]
    _ = _ := by
      rw [Degree.columns]
      by_cases hij : i = j
      · rw [hij, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (Subtype.val_injective.ne hij), ite_eq_right hij]

theorem W_inner (g : H N) (x y : EuclideanSpace ℂ (Axis N)) :
    ⟪(W g).toEuclideanLin x, (W g).toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  apply PiLp.ext
  intro i
  change ((W g)ᴴ *ᵥ W g *ᵥ (fun j => y j)) i = y i
  rw [Matrix.mulVec_mulVec, W_unitary, Matrix.one_mulVec]

theorem diagonal (g : H N) :
    ∃ (z : Axis N → ℂ) (P Q : Matrix (Axis N) (Axis N) ℂ),
      (∀ i, ‖z i‖ = 1) ∧ P * Q = 1 ∧ Q * P = 1 ∧ W g * P = P * Matrix.diagonal z := by
  obtain ⟨b, z, hz, hb⟩ := eigenbasis (W_inner g) (I := Axis N) finrank_euclideanSpace
  let c := (EuclideanSpace.basisFun (Axis N) ℂ).toBasis
  refine ⟨z, c.toMatrix b, b.toMatrix c, hz, ?_, ?_, ?_⟩
  · rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  · rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  · have hc (i j) : c.toMatrix b i j = b j i := by
      rw [Module.Basis.toMatrix_apply]
      exact EuclideanSpace.basisFun_repr _ _ _ _
    ext i j
    rw [Matrix.mul_diagonal, hc, mul_comm, Matrix.mul_apply]
    simp only [hc]
    exact congrArg (fun v : EuclideanSpace ℂ (Axis N) => v i) (hb j)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
