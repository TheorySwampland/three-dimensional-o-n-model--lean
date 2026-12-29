module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! Continuous complex-linear maps on the magnetic space are
determined by bounded real vectors. Indicators of measurable
zero-plane sets suffice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action

open Critical MeasureTheory
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Recovery.Plane.Embedding (realVector)

theorem ext_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : FieldLaw 2} (A B : space μ →L[ℂ] E)
    (h : ∀ (u : Lp ℝ 2 μ.toMeasure) (hu : u ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
      (∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ 1) → A (realVector u hu) = B (realVector u hu))
    (x : space μ) : A x = B x := by
  let P (f : Lp ℂ 2 μ.toMeasure) := A (project μ f) = B (project μ f)
  have hind (c : ℂ) {s : Set (Field 2)} (hs : MeasurableSet[zeroRecord] s)
      (hμs : μ.toMeasure s < ⊤) :
      P (Lp.simpleFunc.indicatorConst 2 (zeroRecord_le s hs) hμs.ne c) := by
    let u := indicatorConstLp 2 (zeroRecord_le s hs) hμs.ne (1 : ℝ)
    have hu' : ⇑u =ᵐ[μ.toMeasure] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have hu : u ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ⟨_, stronglyMeasurable_const.indicator hs, hu'⟩
    have hb : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ 1 := hu'.mono fun ω he => by
      rw [he]
      by_cases hω : ω ∈ s <;> simp [hω]
    have hc : ⇑(indicatorConstLp 2 (zeroRecord_le s hs) hμs.ne c) =ᵐ[μ.toMeasure]
        s.indicator (fun _ => c) := indicatorConstLp_coeFn
    have hval : indicatorConstLp 2 (zeroRecord_le s hs) hμs.ne c = c • complexVector u := by
      apply Lp.ext
      filter_upwards [hc, Lp.coeFn_smul c (complexVector u),
        Complex.ofRealCLM.coeFn_compLp' u, hu'] with ω h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.smul_apply, h₃, h₄]
      by_cases hω : ω ∈ s <;> simp [hω]
    have hp : project μ (complexVector u) = realVector u hu :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (complexVector_mem hu))
    change A (project μ (indicatorConstLp 2 (zeroRecord_le s hs) hμs.ne c)) =
      B (project μ (indicatorConstLp 2 (zeroRecord_le s hs) hμs.ne c))
    rw [hval, map_smul, map_smul, map_smul, hp, h u hu hb]
  have hx : P x.val := by
    apply Lp.induction_stronglyMeasurable zeroRecord_le (by norm_num) P hind ?_ ?_ x.val
      (mem_lpMeas_iff_aestronglyMeasurable.mp x.property)
    · intro f g hf hg _ _ _ hf' hg'
      dsimp [P] at hf' hg' ⊢
      rw [map_add, map_add, map_add, hf', hg']
    · exact isClosed_eq ((A.continuous.comp (project μ).continuous).comp continuous_subtypeVal)
        ((B.continuous.comp (project μ).continuous).comp continuous_subtypeVal)
  have hself : project μ x.val = x :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)
  dsimp only [P] at hx
  simpa only [hself] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action
end
