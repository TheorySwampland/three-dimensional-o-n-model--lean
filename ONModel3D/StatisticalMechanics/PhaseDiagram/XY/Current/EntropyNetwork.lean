module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyTape
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Restrict the paired network to the bonds internal to `Λ` and the
matchings at the inner sites `U`. Only the sites of `U` have balance and
compatibility constraints. Boundary sites have free divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory ProbabilityTheory

variable {Λ U : Finset Site} {β : ℝ}

abbrev RegionTape (Λ : Finset Site) := ↥(internalBonds Λ) → BondTape

abbrev Region (Λ U : Finset Site) := RegionTape Λ × (↥U → SitePair)

def readRegion (Λ U : Finset Site) (ω : Network) : Region Λ U :=
  (ω.1 ∘ internalEmbedding Λ,U.restrict ω.2)

theorem measurable_readRegion (Λ U : Finset Site) : Measurable (readRegion Λ U) :=
  (measurable_sampleTape (internalEmbedding Λ)).prodMap U.measurable_restrict

theorem incident_internal_of_neighborhood (h : neighborhood U ⊆ Λ) :
    incidentBonds U ⊆ internalBonds Λ := by
  intro e he
  obtain ⟨hx,hy⟩ := endpoints_mem he
  exact mem_internal.mpr ⟨h hx,h hy⟩

def regionSiteTape (h : incidentBonds U ⊆ internalBonds Λ) (x : ↥U) (u : RegionTape Λ) :
    SiteTape := fun i => u ⟨sideBond x.val i,
      h (incident_mono (Finset.singleton_subset_iff.mpr x.property) (sideBond_mem x.val i))⟩

theorem regionSiteTape_read (h : incidentBonds U ⊆ internalBonds Λ) (x : ↥U) (ω : Network) :
    regionSiteTape h x (readRegion Λ U ω).1 = siteTape x.val ω.1 := rfl

def RegionValid (h : incidentBonds U ⊆ internalBonds Λ) (z : Region Λ U) : Prop :=
  (∀ x c, siteFlux (regionSiteTape h x z.1) c = 0) ∧
  (∀ x, Fits (regionSiteTape h x z.1) (z.2 x))

def pairFactor (w : ↥U → SitePair) : ℝ :=
  ∏ x, (((∑ i, (w x).1 i) / 2).factorial : ℝ)⁻¹

theorem pairFactor_pos (w : ↥U → SitePair) : 0 < pairFactor w :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (by positivity)

open scoped Classical in
/-- The unnormalized weight with all orientations, copy numbers and
inner matchings specified. -/
def regionWeight (β : ℝ) (h : incidentBonds U ⊆ internalBonds Λ) (z : Region Λ U) : ℝ :=
  if RegionValid h z then weight (fun _ => β/2) (fun e => (z.1 e).1) * pairFactor z.2 else 0

theorem regionWeight_nonneg (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) : 0 ≤ regionWeight β h z := by
  unfold regionWeight
  split
  · exact mul_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _) (pairFactor_pos _).le
  · exact le_rfl

theorem regionWeight_pos_iff (hβ : 0 < β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) : 0 < regionWeight β h z ↔ RegionValid h z := by
  unfold regionWeight
  split
  · rename_i hz
    refine iff_of_true (mul_pos ?_ (pairFactor_pos _)) hz
    exact Finset.prod_pos fun _ _ => div_pos (pow_pos (half_pos hβ) _) (by positivity)
  · rename_i hz
    exact iff_of_false (lt_irrefl _) hz

def regionPairKernel (h : incidentBonds U ⊆ internalBonds Λ) :
    Kernel (RegionTape Λ) (↥U → SitePair) :=
  Kernel.ofFunOfCountable fun u => Measure.pi fun x => (siteLaw (regionSiteTape h x u)).toMeasure

theorem regionPairKernel_apply (h : incidentBonds U ⊆ internalBonds Λ) (u : RegionTape Λ) :
    regionPairKernel h u = Measure.pi fun x => (siteLaw (regionSiteTape h x u)).toMeasure := rfl

instance (h : incidentBonds U ⊆ internalBonds Λ) : IsMarkovKernel (regionPairKernel h) where
  isProbabilityMeasure u := by rw [regionPairKernel_apply]; infer_instance

theorem regionPairKernel_mass (h : incidentBonds U ⊆ internalBonds Λ) {u : RegionTape Λ}
    {w : ↥U → SitePair} (hw : ∀ x, Fits (regionSiteTape h x u) (w x)) :
    (regionPairKernel h u).real {w} = pairFactor w := by
  rw [measureReal_def,regionPairKernel_apply,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun x _ => siteLaw_mass (hw x)

theorem pairingKernel_restrict (h : incidentBonds U ⊆ internalBonds Λ) :
    pairingKernel.map U.restrict = (regionPairKernel h).comap
      (fun v => v ∘ internalEmbedding Λ) (measurable_sampleTape (internalEmbedding Λ)) := by
  apply Kernel.ext
  intro u
  rw [Kernel.map_apply _ U.measurable_restrict,pairingKernel_apply,Measure.infinitePi_map_restrict]
  rfl

theorem networkLaw_region (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    (networkLaw hβ).toMeasure.map (readRegion Λ U) =
      (tapeLaw hβ).toMeasure.map (fun v => v ∘ internalEmbedding Λ) ⊗ₘ regionPairKernel h := by
  let g := fun v : LatticeBond → BondTape => v ∘ internalEmbedding Λ
  have hg : Measurable g := measurable_sampleTape _
  have hd := Finset.measurable_restrict (X := fun _ => SitePair) U
  change ((tapeLaw hβ).toMeasure ⊗ₘ pairingKernel).map
    (Prod.map g id ∘ Prod.map id U.restrict) = _
  rw [← Measure.map_map (hg.prodMap measurable_id) (measurable_id.prodMap hd),
    ← Measure.compProd_map hd,pairingKernel_restrict h,project_kernel]

theorem networkLaw_region_valid (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ) :
    ∀ᵐ z ∂(networkLaw hβ).toMeasure.map (readRegion Λ U), RegionValid h z := by
  apply (ae_map_iff (measurable_readRegion Λ U).aemeasurable MeasurableSet.of_discrete).mpr
  filter_upwards [networkLaw_valid hβ,networkLaw_divergence hβ] with ω hv hd
  exact ⟨fun x c => (siteFlux_eq_divergence x.val ω.1 c).trans (hd x.val c),fun x => hv x.val⟩

/-- Unflipped paired law, first inequality of the box comparison.
The denominator contains two free partition functions on the entire box. -/
theorem networkLaw_internal_le (hβ : 0 ≤ β) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    ((networkLaw hβ).toMeasure.map (readRegion Λ U)).real {z} ≤
      regionWeight β h z / freePartition β Λ ^ 2 := by
  by_cases hz : RegionValid h z
  · rcases z with ⟨u,w⟩
    rw [regionWeight,ite_eq_left hz,measureReal_def,networkLaw_region hβ h,
      compProd_singleton,ENNReal.toReal_mul]
    change ((tapeLaw hβ).toMeasure.map (fun v => v ∘ internalEmbedding Λ)).real {u} *
      (regionPairKernel h u).real {w} ≤ _
    rw [regionPairKernel_mass h hz.2,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (tapeLaw_internal_le hβ Λ u) (pairFactor_pos w).le
  · have he : (networkLaw hβ).toMeasure.map (readRegion Λ U) {z} = 0 := by
      by_contra hn
      exact hz (ae_iff_of_countable.mp (networkLaw_region_valid hβ h) z hn)
    rw [measureReal_def,he,ENNReal.toReal_zero,regionWeight,ite_eq_right hz,zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
