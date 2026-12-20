module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipRegionCount

/-! Pointwise probability comparison after reversal. The original law
of the region supplies the bound for each possible preimage. The choices
of the exterior and of the coin values can all be discarded together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory

variable {Λ U : Finset Site} {β : ℝ}

theorem flipNetwork_internal_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (κ : Measure (Address → Bool)) [IsProbabilityMeasure κ] (z : Region Λ U) :
    ((((networkLaw hβ).toMeasure.prod κ).map (fun t => flipNetwork t.1 t.2)).map
        (readRegion Λ U)).real {z} ≤
      2 ^ boundaryCopies z * (regionWeight β h z / freePartition β Λ ^ 2) := by
  let μ := (networkLaw hβ).toMeasure.prod κ
  let F := fun t : Network × (Address → Bool) => flipNetwork t.1 t.2
  let R := readRegion Λ U
  let E (y : RegionOrigin h z) := (R ∘ (Prod.fst : Network × (Address → Bool) → Network)) ⁻¹' {y.value}
  have hf : MeasurePreserving F μ (μ.map F) := ⟨measurable_flipNetwork,rfl⟩
  have hr (P : Measure Network) : MeasurePreserving R P (P.map R) :=
    ⟨measurable_readRegion Λ U,rfl⟩
  have hp : MeasurePreserving Prod.fst μ (networkLaw hβ).toMeasure := measurePreserving_fst
  have hm := (hr _).comp hp
  have he (y : RegionOrigin h z) :
      μ.real (E y) ≤ regionWeight β h z / freePartition β Λ ^ 2 := by
    refine (hm.measureReal_preimage (measurableSet_singleton y.value).nullMeasurableSet).trans_le ?_
    exact (networkLaw_internal_le hβ h y.value).trans_eq
      (congrArg (· / freePartition β Λ ^ 2) (y.weight_eq β))
  calc
    _ = μ.real ((R ∘ F) ⁻¹' {z}) :=
      (((hr _).comp hf).measureReal_preimage (measurableSet_singleton z).nullMeasurableSet).symm
    _ ≤ μ.real (⋃ y, E y) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hp.quasiMeasurePreserving.ae (networkLaw_valid hβ),
        hm.quasiMeasurePreserving.ae (networkLaw_region_valid hβ h)] with t hv hz ht
      exact Set.mem_iUnion.mpr ⟨⟨R t.1,t.1,t.2,hv,hz,rfl,ht⟩,rfl⟩
    _ ≤ ∑ y, μ.real (E y) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : RegionOrigin h z, regionWeight β h z / freePartition β Λ ^ 2 :=
      Finset.sum_le_sum fun y _ => he y
    _ = (Fintype.card (RegionOrigin h z) : ℝ) * (regionWeight β h z / freePartition β Λ ^ 2) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_regionOrigin_le h z)
      (div_nonneg (regionWeight_nonneg hβ h z) (sq_nonneg _))

theorem flippedLaw_internal_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    ((flippedLaw hβ).toMeasure.map (readRegion Λ U)).real {z} ≤
      2 ^ boundaryCopies z * (regionWeight β h z / freePartition β Λ ^ 2) :=
  flipNetwork_internal_le hβ h coinLaw z

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
