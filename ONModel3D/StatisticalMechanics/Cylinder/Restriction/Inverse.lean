module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Pass from the reversing reflection to a conjugation by the
matrix stabilizer of the first axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N : ℕ+} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin N) ℝ E)

def matrix : (E ≃ₗᵢ[ℝ] E) →* GroupO N where
  toFun r := ⟨_, r.toMatrix_mem_unitaryGroup b b⟩
  map_one' := Subtype.ext (LinearMap.toMatrix_id b.toBasis)
  map_mul' r s := Subtype.ext (LinearMap.toMatrix_mul b.toBasis
    r.toLinearEquiv.toLinearMap s.toLinearEquiv.toLinearMap)

theorem matrix_mem (r : E ≃ₗᵢ[ℝ] E) (hr : r (b 0) = b 0) : matrix b r ∈ H N := by
  intro i
  change (LinearMap.toMatrixOrthonormal b r.toLinearEquiv.toLinearMap) i 0 = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  change ⟪b i, r (b 0)⟫_ℝ = _
  rw [hr, orthonormal_iff_ite.mp b.orthonormal]

theorem matrix_surjective : Function.Surjective (matrix b) := by
  intro g
  let e := LinearMap.toMatrixOrthonormal b
  let f := e.symm g.val
  have hs : f.adjoint * f = 1 := by
    rw [← LinearMap.star_eq_adjoint]
    change star (e.symm g.val) * e.symm g.val = _
    rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  have hi (x y : E) : ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right]
    change ⟪x, (f.adjoint * f) y⟫_ℝ = _
    rw [hs]
    rfl
  refine ⟨(f.isometryOfInner hi).toLinearIsometryEquiv rfl, Subtype.ext ?_⟩
  exact e.apply_symm_apply _

theorem inverse (g : GroupO N) : ∃ u : H N, u.val * g * u.val⁻¹ = g⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  obtain ⟨v,rfl⟩ := matrix_surjective b g
  obtain ⟨r,hr,he⟩ := reversing v (b 0)
  refine ⟨⟨matrix b r,matrix_mem b r hr⟩,?_⟩
  change matrix b r * matrix b v * (matrix b r)⁻¹ = (matrix b v)⁻¹
  rw [← map_mul, he, map_mul, map_inv, mul_inv_cancel_right]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
