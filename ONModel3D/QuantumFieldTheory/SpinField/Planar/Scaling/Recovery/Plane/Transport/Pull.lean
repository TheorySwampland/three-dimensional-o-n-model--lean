module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
public import UniqueCFT.Entropy.Kosaki.GermRegion

/-! The predictor on a spin sample is the orthogonal projection onto
the pulled-back spin information in the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport

open MeasureTheory Filter
open Scaling.Selection.Letter.Packet.Field.Plane
open scoped RealInnerProductSpace Topology

variable {Ξ Ω : Type*} [mΞ : MeasurableSpace Ξ] {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω}

theorem pulled_le (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) :
    MeasurableSpace.comap s I ≤ mΞ :=
  (MeasurableSpace.comap_mono hi).trans hs.measurable.comap_le

private theorem sample_integral (hs : MeasurePreserving s ρ ν)
    {Y : Ω → ℝ} (hy : Integrable Y ν) {A : Set Ω} (ha : MeasurableSet A) :
    (∫ ξ in s ⁻¹' A, (Y ∘ s) ξ ∂ρ) = ∫ ω in A, Y ω ∂ν := by
  rw [← hs.map_eq] at hy ⊢
  exact (setIntegral_map ha hy.aestronglyMeasurable hs.measurable.aemeasurable).symm

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {X : Ω → ℝ}

theorem predict (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) (hx : Integrable X ν) :
    (ν[X | I]) ∘ s =ᵐ[ρ] ρ[X ∘ s | MeasurableSpace.comap s I] := by
  have hm : @Measurable Ξ Ω (MeasurableSpace.comap s I) I s := comap_measurable _
  refine ae_eq_condExp_of_forall_setIntegral_eq (pulled_le hs hi)
    (hs.integrable_comp_of_integrable hx)
    (fun _ _ _ => (hs.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ (stronglyMeasurable_condExp.comp_measurable hm).aestronglyMeasurable
  rintro _ ⟨A,hA,rfl⟩ _
  rw [sample_integral hs integrable_condExp (hi _ hA),sample_integral hs hx (hi _ hA),
    setIntegral_condExp hi hx hA]

theorem sample_projection (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    {u : Lp ℝ 2 ρ} (hu : ⇑u =ᵐ[ρ] X ∘ s) (hx : MemLp X 2 ν) :
    ⇑(Projection.operator ρ (pulled_le hs hi) u) =ᵐ[ρ] (ν[X | I]) ∘ s :=
  (Projection.represents _ u).trans ((condExp_congr_ae hu).trans
    (predict hs hi (hx.integrable one_le_two)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport
end
