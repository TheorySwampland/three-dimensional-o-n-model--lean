module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Root
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Realization of the covariance coefficient in longitudinal-zero/short.md,
line 9. A semidefinite coefficient is allowed, and a map on the space of
readings is well defined once the zero readings have zero seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open scoped InnerProductSpace

namespace Longitudinal

theorem exists_waveRoot {I : Type*} [Fintype I]
    {A : LinearMap.BilinForm ℝ (EuclideanSpace ℝ I)} (hs : A.IsSymm)
    (hp : ∀ x, 0 ≤ A x x) :
    ∃ T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I, ∀ x y, ⟪T x,T y⟫_ℝ = A x y := by
  let E := EuclideanSpace ℝ I
  let K : E →ₗ[ℝ] E :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ E).symm
        (LinearMap.toContinuousLinearMap (A x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have h (x y : E) : ⟪K x,y⟫_ℝ = A x y := InnerProductSpace.toDual_symm_apply
  have hk : K.IsSymmetric := fun x y => by rw [h,real_inner_comm,h,hs.eq]
  obtain ⟨T,hT,ht⟩ := Sparse.exists_symmetric_root hk (fun x => by
    rw [real_inner_comm,h]
    exact hp x)
  exact ⟨T,fun x y => ((hT (T x) y).symm.trans
    (congrArg (fun B : E →ₗ[ℝ] E => ⟪B x,y⟫_ℝ) ht)).trans (h x y)⟩

theorem exists_waveMap {E F V : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup V] [Module ℝ V] (P : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] V)
    (h : ∀ x, P x = 0 → T x = 0) :
    ∃ W : F →ₗ[ℝ] V, ∀ x, W (P x) = T x := by
  have hker : LinearMap.ker P ≤ LinearMap.ker T := fun x hx => h x hx
  let A := ((LinearMap.ker P).liftQ T hker).comp P.quotKerEquivRange.symm.toLinearMap
  obtain ⟨W,hW⟩ := A.exists_extend
  refine ⟨W,fun x => ?_⟩
  let y : LinearMap.range P := ⟨P x,LinearMap.mem_range_self P x⟩
  change W.comp (LinearMap.range P).subtype y = T x
  rw [hW]
  change (LinearMap.ker P).liftQ T hker (P.quotKerEquivRange.symm y) = T x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
