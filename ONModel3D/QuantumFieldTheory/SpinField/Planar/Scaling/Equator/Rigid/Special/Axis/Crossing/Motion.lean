module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Right

/-! Real localization on the two sides of a wedge determines its
modular action on the entire embedded joint spectral space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory QFTInfra.Foundation UniqueCFT.Modular Margin
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {P : Point 2 → ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {S : StandardSubspace E}

theorem motion_eq (h : Law P σ) (hr : Radial P)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hL : Contains J right S.toClosedSubmodule)
    (hR : Contains J left S.toClosedSubmodule.symplComp)
    (s : ℝ) (x : Lp ℂ 2 σ) : motion S s (J x) = J (boostAction h hr s x) := by
  have := h.locallyFinite
  have he : (motion S s).toContinuousLinearMap.comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp (boostAction h hr s).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (dense (h.cone.mono fun _ hz => hz 0) hm hq hcap) ?_
    rintro y ⟨f,hf,hc,hp,hy⟩
    exact wedge_motion h hr hL hR hf hc hp hy s
  exact congrArg (fun A : Lp ℂ 2 σ →L[ℂ] E => A x) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
