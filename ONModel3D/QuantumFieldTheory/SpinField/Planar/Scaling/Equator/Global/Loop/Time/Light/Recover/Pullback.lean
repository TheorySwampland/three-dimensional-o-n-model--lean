module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Exterior observations on a physical subspace -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open scoped InnerProductSpace

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (V : H →ₗᵢ[ℂ] E)

def pullback (T : E →L[ℂ] E) : H →L[ℂ] H :=
  (V.toContinuousLinearMap.adjoint.comp T).comp V.toContinuousLinearMap

theorem pullback_inner (T : E →L[ℂ] E) (x y : H) :
    ⟪x,pullback V T y⟫_ℂ = ⟪V x,T (V y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem pullback_comp (W : E →ₗᵢ[ℂ] F) (T : F →L[ℂ] F) :
    pullback (W.comp V) T = pullback V (pullback W T) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,pullback_inner,pullback_inner]
  rfl

theorem exterior_invariant {T : E →L[ℂ] E} {A : VonNeumannAlgebra H}
    (h : pullback V T ∈ A.commutant) {a : H →L[ℂ] H} (ha : a ∈ A)
    (hu : a ∈ unitary (H →L[ℂ] H)) (x y : H) :
    ⟪V x,T (V y)⟫_ℂ = ⟪V (a x),T (V (a y))⟫_ℂ := by
  have he : pullback V T (a y) = a (pullback V T y) :=
    congrArg (fun L : H →L[ℂ] H => L y) (VonNeumannAlgebra.mem_commutant_iff.mp h a ha).symm
  rw [← pullback_inner,← pullback_inner,he,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  change _ = ⟪x,(star a * a) (pullback V T y)⟫_ℂ
  rw [(Unitary.mem_iff.mp hu).1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
