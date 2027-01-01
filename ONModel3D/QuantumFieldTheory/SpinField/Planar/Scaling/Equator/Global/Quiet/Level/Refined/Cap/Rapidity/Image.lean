module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Derivative
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Scalar wedge coefficients of the first quarter leg. Moving
the real boost to the tested row reverses real time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Scalar (Test)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {K : StandardSubspace H}
    {c Δ θ r a t : ℝ} {b : Test Q c}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem image (he : AngleReach j K ht) (x : H) (b : Test Q c) :
    ∃ F : ℂ → ℂ, (∀ t : ℝ, DifferentiableAt ℂ F t) ∧
      (∀ t : ℝ, F ((-t:ℝ):ℂ) = ⟪unitary K t x,j b.wave⟫_ℂ) ∧
        ∀ᶠ θ in 𝓝 (0:ℝ), ∃ h : b.Good θ, ∀ t : ℝ,
          F (((-t:ℝ):ℂ) + θ*Complex.I) = ⟪unitary K t x,j (b.turn ht h).wave⟫_ℂ := by
  obtain ⟨F,hF,h₀,hθ⟩ := strip he b
  have hm (t : ℝ) (y : H) : ⟪x,unitary K (-t) y⟫_ℂ = ⟪unitary K t x,y⟫_ℂ := by
    rw [← (unitary K t).inner_map_map x,unitary_neg]
    change ⟪_,unitary K t ((unitary K t).symm y)⟫_ℂ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨(innerSL ℂ x) ∘ F,fun t => (innerSL ℂ x).differentiableAt.comp _ (hF t),
    fun t => ?_,?_⟩
  · change ⟪x,F ((-t:ℝ):ℂ)⟫_ℂ = _
    rw [h₀,hm]
  filter_upwards [hθ] with θ h
  obtain ⟨h,h'⟩ := h
  refine ⟨h,fun t => ?_⟩
  change ⟪x,F _⟫_ℂ = _
  rw [h',hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
