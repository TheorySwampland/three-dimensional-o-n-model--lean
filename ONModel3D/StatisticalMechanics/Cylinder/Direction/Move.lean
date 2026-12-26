module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rotate

/-! Move the center of a layer event to any point at the same distance from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

def asMatrix (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : GroupO N :=
  ⟨_, U.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun _ _) (EuclideanSpace.basisFun _ _)⟩

theorem asMatrix_apply (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (v : SpinSpace N) :
    orthogonal (asMatrix U) v = U v := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hm (x : SpinSpace N) : (⇑(b.toBasis.repr x)) = (fun i => x i) := by
    change b.toBasis.equivFun x = _
    rw [OrthonormalBasis.coe_toBasis_repr]
    rfl
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis U.toLinearEquiv.toLinearMap v
  rw [hm, hm] at h
  exact PiLp.ext fun i => congrFun h i

theorem transitive {x y : SpinSpace N} (h : ‖x‖ = ‖y‖) :
    ∃ g : GroupO N, orthogonal g x = y := by
  let U := (ℝ ∙ (x-y))ᗮ.reflection
  exact ⟨asMatrix U, (asMatrix_apply U x).trans (Submodule.reflection_sub h)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end
