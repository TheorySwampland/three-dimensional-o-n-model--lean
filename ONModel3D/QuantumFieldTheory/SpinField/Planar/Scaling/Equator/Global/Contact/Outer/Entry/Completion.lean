module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Completion

/-! Completion of both marginal records preserves domination of the
diagonal law. A single representative works for both measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Critical
open Recovery.Plane.Contact (Dominated)
open Recovery.Plane.Footprint (ambient completed)

theorem dominated_completed {μ : FieldLaw 2} {M L : MeasurableSpace (Field 2)}
    (h : @Dominated (Field 2) ambient (@ProbabilityMeasure.toMeasure _ ambient μ) M L) :
    @Dominated (Field 2) ambient (@ProbabilityMeasure.toMeasure _ ambient μ)
      (completed μ M) (completed μ L) := by
  let _ : MeasurableSpace (Field 2) := ambient
  let ν := μ.toMeasure
  let Δ (x : Field 2) := (x,x)
  let l := ae (ν.prod ν) ⊔ Filter.map Δ (ae ν)
  have hf : Tendsto Prod.fst l (ae ν) :=
    tendsto_sup.mpr ⟨measurePreserving_fst.quasiMeasurePreserving.tendsto_ae,
      tendsto_map'_iff.mpr tendsto_id⟩
  have hg : Tendsto Prod.snd l (ae ν) :=
    tendsto_sup.mpr ⟨measurePreserving_snd.quasiMeasurePreserving.tendsto_ae,
      tendsto_map'_iff.mpr tendsto_id⟩
  have hp : (completed μ M).prod (completed μ L) ≤ eventuallyMeasurableSpace (M.prod L) l := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A,⟨⟨B,hB,he⟩,_⟩,rfl⟩
      exact ⟨Prod.fst ⁻¹' B, measurable_fst hB, hf.eventually he⟩
    rintro _ ⟨A,⟨⟨B,hB,he⟩,_⟩,rfl⟩
    exact ⟨Prod.snd ⁻¹' B, measurable_snd hB, hg.eventually he⟩
  intro S hS hz
  obtain ⟨T,hT,he⟩ := hp S hS
  have he₁ : S =ᵐ[ν.prod ν] T := (eventually_sup.mp he).1
  have he₂ : Δ ⁻¹' S =ᵐ[ν] Δ ⁻¹' T := (eventually_sup.mp he).2
  exact (measure_congr he₂).trans (h T hT ((measure_congr he₁).symm.trans hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
