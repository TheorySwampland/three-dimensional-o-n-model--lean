module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
import UniqueCFT.Analysis.Modular.Exchange

/-! Identification of fixed local operators by their vacuum vectors.
The condition on the fixed vectors is only needed in the reverse direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : E →ₗᵢ[ℂ] H} {N : VonNeumannAlgebra E} {M : VonNeumannAlgebra H}
    {Ω : E} {Ψ : H} {Y : H →L[ℂ] H}

omit [CompleteSpace E] in
/-- Fixing the embedded sector pointwise fixes every local lift. -/
theorem lift_fixed (hc : Cyclic M.commutant Ψ) (hΩ : J Ω = Ψ)
    {U : Motion H} (hu : ∀ x, U (J x) = J x) (hm : conjugate U M ≤ M)
    (hY : Y ∈ M) {X : E →L[ℂ] E} (ha : ∀ x, Y (J x) = J (X x)) :
    U.conjStarAlgEquiv Y = Y := by
  apply eq_of_vacuum hc (hm (mem_conjugate.mpr (by rwa [StarAlgEquiv.symm_apply_apply]))) hY
  have h₀ : U.symm (J Ω) = J Ω :=
    U.injective ((U.apply_symm_apply _).trans (hu Ω).symm)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← hΩ, h₀, ha, hu]

theorem compress_on_image (J : E →ₗᵢ[ℂ] H) (B : H →L[ℂ] H) {x : E}
    (hx : B (J x) ∈ Set.range J) : J (compress J B x) = B (J x) := by
  obtain ⟨y,hy⟩ := hx
  change J (J.toContinuousLinearMap.adjoint (B (J x))) = _
  rw [← hy]
  exact congrArg J (DFunLike.congr_fun J.adjoint_comp_self y)

/-- For a dual magnetic region, the fixed algebra consists exactly
of the strong lifts. No ambient duality is used. -/
theorem fixed_iff_lift (hc : Cyclic M.commutant Ψ) (hΩ : J Ω = Ψ)
    (hp : ∀ B ∈ M, compress J B ∈ N) {ι : Type*} (U : ι → Motion H)
    (hf : ∀ y, (∀ i, U i y = y) ↔ y ∈ Set.range J)
    (hm : ∀ i, conjugate (U i) M ≤ M) (hY : Y ∈ M) :
    (∀ i, (U i).conjStarAlgEquiv Y = Y) ↔
      ∃ X ∈ N, (∀ x, Y (J x) = J (X x)) ∧ (∀ x, star Y (J x) = J (star X x)) := by
  have hu (i : ι) (x : E) : U i (J x) = J x := (hf _).mpr ⟨x,rfl⟩ i
  constructor
  · intro h
    have ha (B : H →L[ℂ] H) (hb : ∀ i, (U i).conjStarAlgEquiv B = B) (x : E) :
        B (J x) = J (compress J B x) := by
      apply (compress_on_image J B _).symm
      apply (hf _).mp
      intro i
      have he := DFunLike.congr_fun (hb i) (U i (J x))
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
        hu] at he
      exact he
    refine ⟨compress J Y, hp _ hY, ha Y h, ?_⟩
    rw [← compress_star]
    exact ha _ (fun i => by rw [map_star, h i])
  · rintro ⟨_,_,ha,_⟩ i
    exact lift_fixed hc hΩ (hu i) (hm i) hY ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
