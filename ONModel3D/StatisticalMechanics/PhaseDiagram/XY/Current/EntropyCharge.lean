module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyNetwork
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceDecorated

/-! Fix the boundary spins of the region and integrate only the inner
ones. In the current expansion the sites of the boundary layer therefore
carry no charge constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {Λ U : Finset Site}

def regionCharge (Λ U : Finset Site) (e : ↥(internalBonds Λ)) : Charge ↥U :=
  inside U e.val.1 / inside U (target e.val)

def fixedPartition (β : ℝ) (Λ U : Finset Site) : ℝ :=
  partition (regionCharge Λ U) (fun _ => β) 1

theorem fixedPartition_pos (β : ℝ) (Λ U : Finset Site) : 0 < fixedPartition β Λ U :=
  partition_pos _ _ _

def regionIncident (h : incidentBonds U ⊆ internalBonds Λ) :
    ↥(incidentBonds U) ↪ ↥(internalBonds Λ) where
  toFun e := ⟨e.val,h e.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun e : ↥(internalBonds Λ) => e.val) he)

theorem regionCharge_outside (e : ↥(internalBonds Λ)) (he : e.val ∉ incidentBonds U) :
    regionCharge Λ U e = 1 := by
  obtain ⟨hx,hy⟩ := not_or.mp (mt mem_incident.mpr he)
  simp [regionCharge,inside,hx,hy]

theorem region_monomial (h : incidentBonds U ⊆ internalBonds Λ) (u : RegionTape Λ)
    (c : Colour) :
    monomial (direction (regionCharge Λ U)) (readCounts c u) =
      monomial (direction (bondCharge U)) (readCounts c (u ∘ regionIncident h)) := by
  symm
  unfold monomial
  refine Fintype.prod_of_injective (bothArrows (regionIncident h))
    (bothArrows (regionIncident h)).injective _ _ ?_ (fun _ => rfl)
  intro a ha
  have he : a.1.val ∉ incidentBonds U := fun he => ha ⟨(⟨a.1.val,he⟩,a.2),rfl⟩
  simp [direction,regionCharge_outside a.1 he]

theorem region_monomial_eq_one_iff (h : incidentBonds U ⊆ internalBonds Λ) (u : RegionTape Λ)
    (c : Colour) :
    monomial (direction (regionCharge Λ U)) (readCounts c u) = 1 ↔
      ∀ x, siteFlux (regionSiteTape h x u) c = 0 := by
  rw [region_monomial h,monomial_eq_one_iff_divergence]
  constructor
  · intro hd x
    exact (siteFlux_boxSiteTape x (u ∘ regionIncident h) c).trans (hd x.val x.property)
  · intro hf x hx
    exact (siteFlux_boxSiteTape ⟨x,hx⟩ (u ∘ regionIncident h) c).symm.trans (hf ⟨x,hx⟩)

open scoped Classical in
theorem region_sector (β : ℝ) (h : incidentBonds U ⊆ internalBonds Λ)
    (u : RegionTape Λ) (c : Colour) :
    sector (direction (regionCharge Λ U)) (rate (fun _ => β)) 1 (readCounts c u) =
      if ∀ x, siteFlux (regionSiteTape h x u) c = 0 then
        weight (fun _ => β/2) (readCounts c u) else 0 := by
  simp only [sector,one_mul,region_monomial_eq_one_iff h]
  rfl

theorem regionPairKernel_fits (h : incidentBonds U ⊆ internalBonds Λ) {u : RegionTape Λ}
    (hu : ∀ x c, siteFlux (regionSiteTape h x u) c = 0) :
    ∀ᵐ w ∂regionPairKernel h u, ∀ x, Fits (regionSiteTape h x u) (w x) :=
  boxPairingKernel_fits (Finset.Subset.refl U) (u ∘ regionIncident h)
    (fun x => balanced_of_flux_zero (hu x .red) (hu x .blue))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
