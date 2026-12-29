module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! # Restriction identities for invariant subspaces -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem pullback_star (V : H →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) :
    pullback V (star X) = star (pullback V X) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,← inner_conj_symm (pullback V X x),
    pullback_inner]

theorem pullback_subtype {K : Submodule ℂ E} [CompleteSpace K] {X : E →L[ℂ] E} {x : K}
    (hx : X x.val ∈ K) : X x.val = (pullback K.subtypeₗᵢ X x).val := by
  let y : K := ⟨X x.val,hx⟩
  have he : y = pullback K.subtypeₗᵢ X x := by
    apply ext_inner_left ℂ
    intro z
    rw [pullback_inner]
    rfl
  exact congrArg Subtype.val he

theorem pullback_mul {K : Submodule ℂ E} [CompleteSpace K] (X : E →L[ℂ] E)
    {Y : E →L[ℂ] E} (hY : ∀ x : K, Y x.val ∈ K) :
    pullback K.subtypeₗᵢ (X*Y) = pullback K.subtypeₗᵢ X * pullback K.subtypeₗᵢ Y := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [mul_apply_eq_comp,pullback_inner,pullback_inner,mul_apply_eq_comp]
  exact congrArg (fun z : E => ⟪x.val,X z⟫_ℂ) (pullback_subtype (hY y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
