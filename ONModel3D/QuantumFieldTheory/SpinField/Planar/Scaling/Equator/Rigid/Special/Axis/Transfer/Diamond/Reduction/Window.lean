module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Reduction.Cone
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable family of small-diamond windows suffices for the common future phase. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation Set MeasureTheory ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open Margin (realWindows spectralLeg)
open Projection (Inside phaseFactor windows)
open Projection.Inversion (ordered plane)
open Projection.Axis (defect)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ : Measure EnergyPoint} {Δ C : ℝ} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {L : ℝ → ClosedSubmodule ℝ E}

theorem future_at_one_of_ae (hm : Monotone L)
    (he : ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))), ∀ F : RealTest, Inside (future b) F →
      phaseFactor Δ • V (spectralLeg σ F) ∈ (L b).symplComp)
    {F : RealTest} (hF : Inside Projection.Inversion.future F) :
    phaseFactor Δ • V (spectralLeg σ F) ∈ (L 1).symplComp := by
  have hnear : ∃ r > (1 : ℝ), ∀ b ∈ Ioo (1 : ℝ) r, Inside (future b) F := by
    by_cases hs : (tsupport ⇑F).Nonempty
    · let g (x : Point 2) := x 0 - ‖plane x‖
      have hg : Continuous g := (continuous_apply 0).sub continuous_plane.norm
      obtain ⟨x, hx, hmin⟩ := hF.1.exists_isMinOn hs hg.continuousOn
      have hx' : 1 + ‖plane x‖ < x 0 := hF.2 hx
      refine ⟨g x, by unfold g; linarith only [hx'], fun b hb => ⟨hF.1,?_⟩⟩
      intro y hy
      change b + ‖plane y‖ < y 0
      have hby : b < g y := hb.2.trans_le (hmin hy)
      unfold g at hby
      linarith only [hby]
    · exact ⟨2, by norm_num, fun _ _ => ⟨hF.1, fun x hx => (hs ⟨x,hx⟩).elim⟩⟩
  obtain ⟨r,hr,hnear⟩ := hnear
  have hp : volume (Ioo (1 : ℝ) r) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hr)
  have hle : volume.restrict (Ioo (1 : ℝ) r) ≤ volume.restrict (Ioi (1 : ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  obtain ⟨b,hb,hphase⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (he.filter_mono (ae_mono hle))
  have hx := hphase F (hnear b hb)
  exact mem_symplComp_iff.mpr fun x hx' => mem_symplComp_iff.mp hx x (hm hb.1.le hx')

variable [CompleteSpace E] [SigmaFinite σ]
    (hk : ∀ F H : RealTest, HasCompactSupport ⇑F → HasCompactSupport ⇑H →
      Integrable (ordered Δ C F H) ∧
        ⟪spectralLeg σ F, spectralLeg σ H⟫_ℂ = ∫ u, ordered Δ C F H u)
    (hD : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (hu : ∀ b > (1 : ℝ), ∀ z ∈ realWindows σ (past b), V z ∈ L b)
    (hz : ∀ F : RealTest, Inside (diamond 1 1) F → ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))),
      defect V (realWindows σ (past b)) (L b) (spectralLeg σ F) = 0)

include hk hD hclose hu hz in
theorem past_future_of_windows :
    ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))), ∀ F : RealTest, Inside (future b) F →
      phaseFactor Δ • V (spectralLeg σ F) ∈ (L b).symplComp := by
  let : MeasurableSpace.CountablyGenerated EnergyPoint := BorelSpace.countablyGenerated
  let : IsSeparable σ := isSeparable_of_sigmaFinite σ
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let W := windows (spectralLeg σ) (diamond 1 1)
  obtain ⟨P,hcount,hPW,hWP⟩ := TopologicalSpace.exists_countable_dense_subset W
  let : Countable P := hcount.to_subtype
  let source : P → Lp ℂ 2 σ := Subtype.val
  have hr : range source = P := Subtype.range_coe
  let X := Submodule.span ℂ P
  have hspan : Submodule.span ℂ W ≤ X.topologicalClosure :=
    Submodule.span_le.mpr fun _ hx => closure_mono (Submodule.subset_span : P ⊆ (X : Set _)) (hWP hx)
  have hd : Dense (X : Set (Lp ℂ 2 σ)) := by
    intro z
    exact closure_minimal hspan isClosed_closure
      (hD (diamond 1 1) (diamond_nonempty (by norm_num)) (diamond_open 1 1) z)
  refine past_future_ae hk hD hclose source (hr.symm ▸ hd) hu ?_
  intro j
  obtain ⟨F,hF,hval⟩ := hPW j.property
  change ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))), defect V (realWindows σ (past b)) (L b) j.val = 0
  rw [← hval]
  exact hz F hF

include hk hD hclose hu hz in
theorem future_at_one_of_windows (hm : Monotone L)
    {F : RealTest} (hF : Inside Projection.Inversion.future F) :
    phaseFactor Δ • V (spectralLeg σ F) ∈ (L 1).symplComp :=
  future_at_one_of_ae hm (past_future_of_windows hk hD hclose hu hz) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
