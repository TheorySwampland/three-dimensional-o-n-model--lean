module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Reduction

/-! The zero-defect comparison transports phased future readings on a common set of cone heights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation Filter Set MeasureTheory
open Critical.Rotation (EnergyPoint)
open Margin (realWindows spectralLeg)
open Projection (Inside phaseFactor windows)
open Projection.Inversion (ordered)
open Projection.Axis (defect)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ : Measure EnergyPoint} {Δ C : ℝ} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    (hk : ∀ F H : RealTest, HasCompactSupport ⇑F → HasCompactSupport ⇑H →
      Integrable (ordered Δ C F H) ∧
        ⟪spectralLeg σ F, spectralLeg σ H⟫_ℂ = ∫ u, ordered Δ C F H u)

include hk

theorem past_future_of_defect_zero {b : ℝ} {L : ClosedSubmodule ℝ E} {P : Set (Lp ℂ 2 σ)}
    (hclose : closure (windows (spectralLeg σ) (past b)) = (realWindows σ (past b) : Set (Lp ℂ 2 σ)))
    (hs : Standard (realWindows σ (past b))) (hu : ∀ z ∈ realWindows σ (past b), V z ∈ L)
    (hd : Dense (Submodule.span ℂ P : Set (Lp ℂ 2 σ)))
    (hz : ∀ x ∈ P, defect V (realWindows σ (past b)) L x = 0)
    {F : RealTest} (hF : Inside (future b) F) :
    phaseFactor Δ • V (spectralLeg σ F) ∈ L.symplComp := by
  have he := phased_future_mem hk hclose (fun _ hx _ hy => past_future_phase Δ hx hy) hF
  simpa only [map_smul] using defect_zero_sympl hs hu hd hz he

theorem past_future_ae {ι : Type*} [Countable ι] {L : ℝ → ClosedSubmodule ℝ E}
    (hD : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (source : ι → Lp ℂ 2 σ) (hd : Dense (Submodule.span ℂ (range source) : Set (Lp ℂ 2 σ)))
    (hu : ∀ b > (1 : ℝ), ∀ z ∈ realWindows σ (past b), V z ∈ L b)
    (hz : ∀ j, ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))),
      defect V (realWindows σ (past b)) (L b) (source j) = 0) :
    ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))), ∀ F : RealTest, Inside (future b) F →
      phaseFactor Δ • V (spectralLeg σ F) ∈ (L b).symplComp := by
  have he : ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))), ∀ j,
      defect V (realWindows σ (past b)) (L b) (source j) = 0 := ae_all_iff.mpr hz
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he] with b hb hz'
  intro F hF
  refine past_future_of_defect_zero hk (hclose _) (past_standard hk hD hclose b) (hu b hb) hd ?_ hF
  rintro _ ⟨j,rfl⟩
  exact hz' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
