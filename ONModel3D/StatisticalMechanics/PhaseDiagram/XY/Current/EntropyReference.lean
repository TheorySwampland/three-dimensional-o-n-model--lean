module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyCharge

/-! Reference law for the entropy comparison. Both colours use the same
fixed boundary here. Their common zero-charge partition function occurs
twice, and all compatible matching probabilities are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory

variable {Λ U : Finset Site} {β : ℝ}

def fixedLaw (hβ : 0 ≤ β) (Λ U : Finset Site) :
    ProbabilityMeasure (Arrow ↥(internalBonds Λ) → ℕ) :=
  law (regionCharge Λ U) (fun _ => hβ)

def referenceTapeLaw (hβ : 0 ≤ β) (Λ U : Finset Site) : ProbabilityMeasure (RegionTape Λ) :=
  let ρ := (fixedLaw hβ Λ U).toMeasure
  ⟨(ρ.prod ρ).bind (fun p => (drawBox (joint p.1 p.2)).toMeasure),
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun _ => (drawBox _).property)⟩

theorem referenceTapeLaw_atom (hβ : 0 ≤ β) (U : Finset Site) (u : RegionTape Λ) :
    (referenceTapeLaw hβ Λ U).toMeasure.real {u} =
      (fixedLaw hβ Λ U).toMeasure.real {readCounts .red u} *
      (fixedLaw hβ Λ U).toMeasure.real {readCounts .blue u} *
      (drawBox (fun e => tally (u e))).toMeasure.real {u} := by
  let ρ := (fixedLaw hβ Λ U).toMeasure
  have hj : joint (readPair u).1 (readPair u).2 = fun i => tally (u i) :=
    funext (joint_readCounts u)
  have hp : {readPair u} = {readCounts .red u} ×ˢ {readCounts .blue u} :=
    Set.singleton_prod_singleton.symm
  change ((ρ.prod ρ).bind (fun p => (drawBox (joint p.1 p.2)).toMeasure)).real {u} = _
  rw [measureReal_def,Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable,lintegral_countable',tsum_eq_single (readPair u)]
  · rw [hj,hp,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,mul_comm]
    rfl
  · intro p hn
    rw [drawBox_singleton_zero p u hn,zero_mul]

open scoped Classical in
theorem referenceTapeLaw_mass (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (u : RegionTape Λ) :
    (referenceTapeLaw hβ Λ U).toMeasure.real {u} =
      if ∀ x c, siteFlux (regionSiteTape h x u) c = 0 then
        weight (fun _ => β/2) (fun e => (u e).1) / fixedPartition β Λ U ^ 2 else 0 := by
  rw [referenceTapeLaw_atom,fixedLaw,law_mass,law_mass,mass,mass,
    region_sector β h u .red,region_sector β h u .blue]
  by_cases hr : ∀ x, siteFlux (regionSiteTape h x u) .red = 0
  · by_cases hb : ∀ x, siteFlux (regionSiteTape h x u) .blue = 0
    · have hu : ∀ x c, siteFlux (regionSiteTape h x u) c = 0 := by
        intro x c
        cases c
        · exact hr x
        · exact hb x
      rw [ite_eq_left hr,ite_eq_left hb,ite_eq_left hu,div_mul_div_comm,div_mul_eq_mul_div,
        drawBox_weight,fixedPartition,pow_two]
    · have hu : ¬ ∀ x c, siteFlux (regionSiteTape h x u) c = 0 :=
        fun hh => hb (fun x => hh x .blue)
      rw [ite_eq_right hb,zero_div,mul_zero,zero_mul,ite_eq_right hu]
  · have hu : ¬ ∀ x c, siteFlux (regionSiteTape h x u) c = 0 :=
      fun hh => hr (fun x => hh x .red)
    rw [ite_eq_right hr,zero_div,zero_mul,zero_mul,ite_eq_right hu]

def referenceLaw (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    ProbabilityMeasure (Region Λ U) :=
  ⟨(referenceTapeLaw hβ Λ U).toMeasure ⊗ₘ regionPairKernel h,inferInstance⟩

theorem referenceLaw_singleton (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    (referenceLaw hβ h).toMeasure.real {z} = regionWeight β h z / fixedPartition β Λ U ^ 2 := by
  rcases z with ⟨u,w⟩
  change ((referenceTapeLaw hβ Λ U).toMeasure ⊗ₘ regionPairKernel h).real {(u,w)} = _
  rw [measureReal_def,compProd_singleton,ENNReal.toReal_mul]
  change (referenceTapeLaw hβ Λ U).toMeasure.real {u} * (regionPairKernel h u).real {w} = _
  rw [referenceTapeLaw_mass hβ h]
  by_cases hu : ∀ x c, siteFlux (regionSiteTape h x u) c = 0
  · rw [ite_eq_left hu]
    by_cases hw : ∀ x, Fits (regionSiteTape h x u) (w x)
    · have hv : RegionValid h (u,w) := ⟨hu,hw⟩
      rw [regionPairKernel_mass h hw,regionWeight,ite_eq_left hv,div_mul_eq_mul_div]
    · have hn : ¬ RegionValid h (u,w) := fun hv => hw hv.2
      have hz : regionPairKernel h u {w} = 0 := by
        by_contra hp
        exact hw (ae_iff_of_countable.mp (regionPairKernel_fits h hu) w hp)
      rw [measureReal_def,hz,ENNReal.toReal_zero,mul_zero,regionWeight,ite_eq_right hn,zero_div]
  · have hn : ¬ RegionValid h (u,w) := fun hv => hu hv.1
    rw [ite_eq_right hu,zero_mul,regionWeight,ite_eq_right hn,zero_div]

theorem hasSum_regionWeight (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    HasSum (regionWeight β h) (fixedPartition β Λ U ^ 2) := by
  have hs := (hasSum_real_atom (referenceLaw hβ h).toMeasure).mul_right (fixedPartition β Λ U ^ 2)
  rw [one_mul] at hs
  apply hs.congr_fun
  intro z
  rw [referenceLaw_singleton,div_mul_cancel₀ _ (pow_ne_zero _ (fixedPartition_pos _ _ _).ne')]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
