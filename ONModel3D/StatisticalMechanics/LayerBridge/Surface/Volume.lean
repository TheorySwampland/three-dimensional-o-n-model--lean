module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Finite-volume laws have all the prescribed updates one layer inside
their volume, os/vector/surface.md, lines 3–10 and 100–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open PhaseDiagram

variable {N : ℕ+}

theorem inRegion_volume (β : ℝ) (L : ℕ) {Ω : Finset Site} (h : box (L+1) ⊆ Ω)
    (b : Site → SpinSpace N) (σ : SpinConfiguration N) :
    InRegion β (box L) (volumeLaw β Ω b σ) := by
  intro D hD
  have he := (incident_mono hD).trans (XY.Current.Packing.incident_box L)
  have hi : neighborhood D ⊆ box (L+1) :=
    Finset.union_subset (hD.trans (Pressure.box_succ L)) (Finset.union_subset
      (Finset.image_subset_iff.mpr fun _ hx => (XY.Current.mem_internal.mp (he hx)).1)
      (Finset.image_subset_iff.mpr fun _ hx => (XY.Current.mem_internal.mp (he hx)).2))
  exact updates_iff.mpr (integral_resample_of_interior β (hi.trans h) b σ)

theorem inRegion_update (β : ℝ) (L : ℕ) {Ω : Finset Site} (h : box (L+1) ⊆ Ω)
    (σ : SpinConfiguration N) : InRegion β (box L) (updateLaw β Ω σ) :=
  inRegion_volume β L h (fun x => (σ x).val) σ

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
