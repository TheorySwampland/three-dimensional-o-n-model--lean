module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyComparison
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyMoment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipRegionLaw

/-! The flipped law pays for its possible preimages only at the boundary.
It retains every bond multiplicity, so the expected extra logarithmic
cost is at most `12 β log 2` per boundary site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory InformationTheory

variable {β : ℝ} {Λ U : Finset Site}

theorem flippedLaw_boundaryCopies (hβ : 0 ≤ β) (Λ U : Finset Site) :
    Integrable (fun z => (boundaryCopies z : ℝ)) ((flippedLaw hβ).toMeasure.map (readRegion Λ U)) ∧
      (∫ z, (boundaryCopies z : ℝ) ∂(flippedLaw hβ).toMeasure.map (readRegion Λ U)) ≤
        12 * β * (Λ \ U).card := by
  rw [flippedLaw_eq]
  have hf : MeasurePreserving Prod.fst ((networkLaw hβ).toMeasure.prod coinLaw)
      (networkLaw hβ).toMeasure := measurePreserving_fst
  exact boundaryCopies_of_preserving hβ hf measurable_flipNetwork
    (Eventually.of_forall fun p e => flipNetwork_length p.1 p.2 e) Λ U

theorem flippedLaw_reference_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    ((flippedLaw hβ).toMeasure.map (readRegion Λ U)).real {z} ≤
      Real.exp (24 * β * (Λ \ U).card) * 2 ^ boundaryCopies z *
        (referenceLaw hβ h).toMeasure.real {z} := by
  refine (flippedLaw_internal_le hβ h z).trans ?_
  refine (mul_le_mul_of_nonneg_left (regionWeight_le_reference hβ h z)
    (pow_nonneg zero_le_two _)).trans_eq ?_
  ac_rfl

theorem klDiv_flippedLaw_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    klDiv ((flippedLaw hβ).toMeasure.map (readRegion Λ U)) (referenceLaw hβ h).toMeasure ≤
      ENNReal.ofReal ((24 * β + 12 * β * Real.log 2) * (Λ \ U).card) := by
  have hp : IsProbabilityMeasure ((flippedLaw hβ).toMeasure.map (readRegion Λ U)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_readRegion Λ U).aemeasurable).mpr
      (flippedLaw hβ).property
  obtain ⟨hi,hb⟩ := flippedLaw_boundaryCopies hβ Λ U
  refine (klDiv_le_boundary (b := boundaryCopies) hi (flippedLaw_reference_le hβ h)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [add_mul,mul_right_comm (12 * β)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (Real.log_nonneg one_le_two))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
