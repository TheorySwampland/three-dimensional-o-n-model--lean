module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Entropy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyReference

/-! The unflipped network satisfies the pointwise box comparison and
the resulting surface bound on its relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory InformationTheory

variable {Λ U : Finset Site} {β : ℝ}

theorem referenceLaw_pos_iff (hβ : 0 < β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    0 < (referenceLaw hβ.le h).toMeasure.real {z} ↔ RegionValid h z := by
  rw [referenceLaw_singleton,div_pos_iff_of_pos_right (pow_pos (fixedPartition_pos _ _ _) _),
    regionWeight_pos_iff hβ]

theorem regionWeight_le_reference (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    regionWeight β h z / freePartition β Λ ^ 2 ≤
      Real.exp (24 * β * (Λ \ U).card) * (referenceLaw hβ h).toMeasure.real {z} := by
  rw [referenceLaw_singleton,← mul_div_assoc,div_le_div_iff₀
    (pow_pos (freePartition_pos _ _) _) (pow_pos (fixedPartition_pos _ _ _) _)]
  refine (mul_le_mul_of_nonneg_left (fixedPartition_sq_le hβ (inner_subset h))
    (regionWeight_nonneg hβ h z)).trans_eq ?_
  ac_rfl

/-- The bound holds for every atom, including those with forbidden
internal fluxes or incompatible pairings. -/
theorem networkLaw_reference_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    ((networkLaw hβ).toMeasure.map (readRegion Λ U)).real {z} ≤
      Real.exp (24 * β * (Λ \ U).card) * (referenceLaw hβ h).toMeasure.real {z} :=
  (networkLaw_internal_le hβ h z).trans (regionWeight_le_reference hβ h z)

theorem klDiv_networkLaw_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    klDiv ((networkLaw hβ).toMeasure.map (readRegion Λ U)) (referenceLaw hβ h).toMeasure ≤
      ENNReal.ofReal (24 * β * (Λ \ U).card) := by
  let P := (networkLaw hβ).toMeasure.map (readRegion Λ U)
  have hp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_readRegion Λ U).aemeasurable).mpr
      (networkLaw hβ).property
  have he := klDiv_le_of_singleton_le (P := P) (Q := (referenceLaw hβ h).toMeasure)
    (integrable_const (24 * β * (Λ \ U).card)) (networkLaw_reference_le hβ h)
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,add_sub_cancel_right] using he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
