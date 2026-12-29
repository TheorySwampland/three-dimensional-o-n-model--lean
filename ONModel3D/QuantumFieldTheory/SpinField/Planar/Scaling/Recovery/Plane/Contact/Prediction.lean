module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization

/-! Projections of bounded magnetic cylinders have representatives
on the original lattice satisfying the same uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical MeasureTheory Filter Transport
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (represents)

variable {Ξ Ω : Type*} {I : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} {s : Ξ → Ω}
    {C : ℝ}

theorem bounded_projection (hi : I ≤ m) [IsProbabilityMeasure ν]
    {x : Lp ℝ 2 ν} (hx : ∀ᵐ ω ∂ν, |x ω| ≤ C) :
    ∀ᵐ ω ∂ν, |(record ν hi).starProjection x ω| ≤ C := by
  have hlo := condExp_mono (m := I) (integrable_const (-C)) ((Lp.memLp x).integrable one_le_two)
    (hx.mono fun _ h => (abs_le.mp h).1)
  have hhi := condExp_mono (m := I) ((Lp.memLp x).integrable one_le_two) (integrable_const C)
    (hx.mono fun _ h => (abs_le.mp h).2)
  rw [condExp_const hi] at hlo hhi
  filter_upwards [hlo,hhi,represents hi x] with ω h₁ h₂ h₃
  change (record ν hi).starProjection x ω = _ at h₃
  rw [h₃]
  exact abs_le.mpr ⟨h₁,h₂⟩

theorem bounded_realization (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    {x : Lp ℝ 2 ρ} (hc : 0 ≤ C) (hx : ∀ᵐ ξ ∂ρ, |x ξ| ≤ C) :
    ∃ W : Ω → ℝ, Measurable[I] W ∧ (∀ ω, |W ω| ≤ C) ∧
      ⇑((record ρ (pulled_le hs hi)).starProjection x) =ᵐ[ρ] W ∘ s := by
  let P := record ρ (pulled_le hs hi)
  obtain ⟨f,hf,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (P.starProjection_apply_mem x)
  obtain ⟨g,hg,rfl⟩ := Measurable.exists_eq_measurable_comp (mY := I) (f := s) hf.measurable
  refine ⟨fun ω => max (-C) (min C (g ω)),measurable_const.max (measurable_const.min hg),
    fun _ => abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr hc |>.trans hc) (min_le_left _ _)⟩,?_⟩
  filter_upwards [he,bounded_projection (pulled_le hs hi) hx] with ξ hξ hb
  rw [hξ] at hb ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ((congrArg (max (-C)) (min_eq_right hu)).trans (max_eq_right hl)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
