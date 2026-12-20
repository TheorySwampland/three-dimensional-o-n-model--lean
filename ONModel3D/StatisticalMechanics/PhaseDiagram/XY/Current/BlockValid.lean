module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockSplitInterface

/-! At sites outside all the blocks every incident bond is exterior.
Thus each exterior constraint depends only on the shared coordinates.
Inside a block the neighbouring data consist exactly of its internal
coordinates and the crossing labels supplied by its interface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Placement

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)

/-- Both endpoints of a block's internal bond belong to the same block,
so such a bond cannot be incident to an exterior site. -/
theorem outer_not_internal (x : P.OuterSite hS) (e : ↥(internalBonds Λ))
    (he : e.val ∈ incidentBonds {x.val.val}) : e ∉ Set.range (P.bond hS) := by
  rintro ⟨⟨i,b⟩,rfl⟩
  rw [P.bond_val] at he
  obtain ⟨hs,ht⟩ := mem_internal.mp b.property
  apply x.property
  rcases mem_incident.mp he with h | h
  · exact ⟨(i,⟨b.val.1,hs⟩),Subtype.ext (Finset.mem_singleton.mp h)⟩
  · have heq : target (moveBond (P.shift i) b.val) = P.shift i + target b.val := add_assoc _ _ _
    rw [heq] at h
    exact ⟨(i,⟨target b.val,ht⟩),Subtype.ext (Finset.mem_singleton.mp h)⟩

def outerSideBond (h : incidentBonds U ⊆ internalBonds Λ) (x : P.OuterSite hS)
    (d : Side) : P.OuterBond hS :=
  let e : ↥(internalBonds Λ) := ⟨sideBond x.val.val d,
    h (incident_mono (Finset.singleton_subset_iff.mpr x.val.property) (sideBond_mem x.val.val d))⟩
  ⟨e,P.outer_not_internal hS x e (sideBond_mem x.val.val d)⟩

def outerSiteTape (h : incidentBonds U ⊆ internalBonds Λ) (x : P.OuterSite hS)
    (u : P.Outer hS) : SiteTape :=
  fun d => u.1 (P.outerSideBond hS h x d)

theorem regionSiteTape_outer (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) (x : P.OuterSite hS) :
    regionSiteTape h x.val z.1 = P.outerSiteTape hS h x (P.split hS z).1 := by
  funext d
  exact (P.split_outer_bond hS z (P.outerSideBond hS h x d)).symm

/-- All constraints at the sites whose pairings are held fixed. -/
def OuterValid (h : incidentBonds U ⊆ internalBonds Λ) (u : P.Outer hS) : Prop :=
  (∀ x c, siteFlux (P.outerSiteTape hS h x u) c = 0) ∧
  ∀ x, Fits (P.outerSiteTape hS h x u) (u.2 x)

theorem regionValid_split (hV : neighborhood S ⊆ V) (h : incidentBonds U ⊆ internalBonds Λ)
    (z : Region Λ U) :
    RegionValid h z ↔ P.OuterValid hS h (P.split hS z).1 ∧
      ∀ i, LocalValid (P.interface hS hV i (P.split hS z).1) ((P.split hS z).2 i) := by
  constructor
  · intro hz
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x c
      rw [← P.regionSiteTape_outer hS h z x]
      exact hz.1 x.val c
    · intro x
      rw [← P.regionSiteTape_outer hS h z x,P.split_outer_site]
      exact hz.2 x.val
    · intro i
      constructor
      · intro x c
        rw [← P.regionSiteTape_split hS hV h z i x]
        exact hz.1 _ c
      · intro x
        change Fits (boxSiteTape x (joinTape (P.interface hS hV i (P.split hS z).1)
          ((P.split hS z).2 i).1)) (((P.split hS z).2 i).2 x)
        rw [← P.regionSiteTape_split hS hV h z i x,P.split_site]
        exact hz.2 _
  · rintro ⟨ho,hl⟩
    have hall (x : ↥U) : (∀ c, siteFlux (regionSiteTape h x z.1) c = 0) ∧
        Fits (regionSiteTape h x z.1) (z.2 x) := by
      by_cases hx : x ∈ Set.range (P.site hS)
      · obtain ⟨⟨i,t⟩,rfl⟩ := hx
        rw [P.regionSiteTape_split hS hV h z i t,← P.split_site hS z i t]
        exact ⟨(hl i).1 t,(hl i).2 t⟩
      · let u : P.OuterSite hS := ⟨x,hx⟩
        change (∀ c, siteFlux (regionSiteTape h u.val z.1) c = 0) ∧
          Fits (regionSiteTape h u.val z.1) (z.2 u.val)
        rw [P.regionSiteTape_outer hS h z u,← P.split_outer_site hS z u]
        exact ⟨ho.1 u,ho.2 u⟩
    exact ⟨fun x => (hall x).1,fun x => (hall x).2⟩

theorem regionValid_split_symm (hV : neighborhood S ⊆ V)
    (h : incidentBonds U ⊆ internalBonds Λ) (u : P.Outer hS) (b : Fin n → Region S S) :
    RegionValid h ((P.split hS).symm (u,b)) ↔ P.OuterValid hS h u ∧
      ∀ i, LocalValid (P.interface hS hV i u) (b i) := by
  rw [P.regionValid_split hS hV h,Equiv.apply_symm_apply]

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
