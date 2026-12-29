module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Volume

/-! Localizing a pushed real window requires only its spectral
integral in the original variables and the image of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Turn Set
open Critical.Rotation (EnergyPoint)
open scoped ContDiff

variable {σ : Measure EnergyPoint}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : Set Event} {L : ClosedSubmodule ℝ E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

def Contains (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (U : Set Event) (L : ClosedSubmodule ℝ E) : Prop :=
  ∀ (f : Event → ℝ) (v : Lp ℂ 2 σ), ContDiff ℝ ∞ f → HasCompactSupport f →
    (⇑v =ᵐ[σ] fun z => ∫ p, (f p : ℂ) * Boost.wave (origin p z)) →
    tsupport f ⊆ U → J v ∈ L

def right : Set Event := {p | |p.1| < p.2 0}
def left : Set Event := {p | |p.1| < -p.2 0}

theorem Contains.image (h : Contains J U L) (e : Event ≃ₜ Event)
    (hd : ContDiff ℝ ∞ e.symm) (hm : MeasurePreserving e volume volume)
    {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {v : Lp ℂ 2 σ} (hv : ⇑v =ᵐ[σ] fun z => ∫ p, (f p : ℂ) * Boost.wave (origin (e p) z))
    (hs : ∀ p ∈ tsupport f, e p ∈ U) : J v ∈ L := by
  refine h (f ∘ e.symm) v (hf.comp hd) (hc.comp_homeomorph _) (hv.trans ?_) ?_
  · refine .of_forall fun z => ?_
    have hi := hm.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun p => (f (e.symm p) : ℂ) * Boost.wave (origin p z))
    simpa only [Homeomorph.symm_apply_apply,Function.comp_apply] using hi
  · rw [tsupport_comp_eq_preimage,e.preimage_symm]
    exact image_subset_iff.mpr fun p hp => hs p hp

theorem Contains.lower (h : Contains J right L) (s : ℝ)
    {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hp : tsupport f ⊆ right)
    {v : Lp ℂ 2 σ} (hv : ⇑v =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (origin (lorentz s p) z)) : J v ∈ L :=
  h.image (lorentz s).toHomeomorph (lorentz s).symm.contDiff (lorentz_preserving s)
    hf hc hv fun p h' => (lorentz_wedge_iff s p).mpr (hp h')

theorem Contains.upper (h : Contains J left L) (s : ℝ)
    {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hp : tsupport f ⊆ right)
    {v : Lp ℂ 2 σ} (hv : ⇑v =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (origin (Turn.flip (lorentz s p)) z)) : J v ∈ L :=
  h.image ((lorentz s).trans Turn.flip).toHomeomorph ((lorentz s).trans Turn.flip).symm.contDiff
    (flip_preserving.comp (lorentz_preserving s)) hf hc hv fun p h' =>
      (flip_lorentz_opposite_iff s p).mpr (hp h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
