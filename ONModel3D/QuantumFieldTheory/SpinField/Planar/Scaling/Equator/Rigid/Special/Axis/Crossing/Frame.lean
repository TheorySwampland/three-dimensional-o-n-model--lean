module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.EventFrame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Windows
import Mathlib.Tactic.Ring

/-! Pull the physical embedding into the coordinates of each shifted
wedge. Only localization of compact real windows is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set Vacuum Margin QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open Turn (Event origin eventFrame)

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E}

def InNet (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) : Prop :=
  ∀ U : Region, IsOpen U → Contains J (location 0 ⁻¹' U) (network G U)

theorem InNet.cones (hl : InNet G J) : Boost.Localizes G J :=
  fun _ _ hf hc hv _ _ hs => hl _ (isOpen_cone _) _ _ hf hc hv (image_subset_iff.mp hs)

theorem InNet.frame (hl : InNet G J) (h : Law P σ) (hr : Radial P)
    (t θ : ℝ) {U : Region} (ho : IsOpen U) :
    Contains (J.comp (frameAction h hr θ t)) (location 0 ⁻¹' U)
      (network G (Turn.frame t θ '' U)) := by
  intro f v hf hc hv hp
  refine (hl _ ((Turn.frame t θ).isOpen_image.mpr ho)).image (eventFrame t θ)
    (Turn.eventFrame_inverse_smooth t θ) (Turn.eventFrame_preserving t θ)
    hf hc (v := frameAction h hr θ t v) ?_ ?_
  · filter_upwards [frameAction_apply h hr θ t v,
      (Turn.pull_preserving h hr θ).quasiMeasurePreserving.ae_eq_comp hv] with z hz h'
    change v (Turn.pull θ z) = ∫ p, (f p : ℂ) * Boost.wave (origin p (Turn.pull θ z)) at h'
    rw [hz,h',← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [Turn.eventFrame_origin,Boost.wave_add]
    ring
  · intro p h'
    exact ⟨location 0 p,hp h',(Turn.eventFrame_location t θ p).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
