module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Opposite

/-! A real local embedding intertwines the modular group of every
shifted wedge with the corresponding affine spectral boost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.InNet

open MeasureTheory Vacuum Margin UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {P : QFTInfra.Foundation.Point 2 → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E} {R : ℝ → Motion E}

theorem transports (hl : InNet G J) (h : Law P σ) (hr : Radial P)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (H : Shift G) (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V)) : Boost.Transports G J := by
  intro f x hx t θ s
  let U := J.comp (frameAction h hr θ t)
  let M := G.net.alg (wedge t 0 θ)
  have hs : StandardAt M G.vacuum := Turn.standard H hV hR t θ
  let S := standard hs.1 hs.2
  have h₁ : Contains U right S.toClosedSubmodule := by
    have hi := hl.frame h hr t θ (isOpen_region 0)
    have he : location 0 ⁻¹' region 0 = right := Set.ext Turn.location_wedge_iff
    rw [he,network,Turn.frame_region H hR] at hi
    exact hi
  have h₂ : Contains U left S.toClosedSubmodule.symplComp := by
    have hi := hl.frame h hr t θ (isOpen_opposite 0)
    have he : location 0 ⁻¹' opposite 0 = left := Set.ext Turn.location_opposite_iff
    rw [he] at hi
    intro g v hg hc hv hp
    exact commutant_le M G.vacuum (localSpace_mono (Turn.frame_opposite_le H hR t θ)
      G.vacuum (hi g v hg hc hv hp))
  refine ⟨_,conjugatedBoost_transform h hr θ t s x f hx,?_⟩
  have he := motion_eq h hr hm hq hcap h₁ h₂ s (frameInverse h hr θ t x)
  have hx' : U (frameInverse h hr θ t x) = J x :=
    congrArg J (frame_rightInverse h hr θ t x)
  rw [hx'] at he
  rw [boostAt_eq hs,Real.log_exp]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.InNet
