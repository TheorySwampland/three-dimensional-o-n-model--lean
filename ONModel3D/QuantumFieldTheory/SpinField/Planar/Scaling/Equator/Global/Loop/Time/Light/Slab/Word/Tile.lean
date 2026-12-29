module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Local

/-! # Disjoint local ratios on the growing chessboard periods -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


open Angular
open Chess (period ratio)
open UniqueCFT.Entropy

variable {s t : Finset Bit}

theorem period_subset {b d : ℕ+} (a : Flat.Section b d) (A : Finset Sweep.Site) :
    periodNeighbourhood (A.image (sectionAt a)) ⊆ (edgeNeighbourhood A).image (sectionAt a) := by
  intro i hi
  rcases mem_periodNeighbourhood.mp hi with h | ⟨j,h | h⟩
  · exact Finset.image_subset_image (subset_edgeNeighbourhood A) h
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨x + edgeStep j, edgeEnd_mem_neighbourhood
      (mem_edgeStarts.mpr (.inl hx)), ?_⟩
    rw [sectionAt_step,he,sub_add_cancel]
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨x - edgeStep j, edgeStart_mem_neighbourhood (j := j)
      (mem_edgeStarts.mpr (.inr (by rwa [sub_add_cancel]))), ?_⟩
    apply add_right_cancel (b := sectionStep b d j)
    rw [← sectionAt_step,sub_add_cancel,he]

/-- Include all nearest neighbors used by a matrix ratio. -/
abbrev incidentSites (s : Finset Bit) := edgeNeighbourhood (s.image Prod.fst)

theorem disjoint_of_incidentSites (h : Disjoint (incidentSites s) (incidentSites t)) : Disjoint s t :=
  Finset.disjoint_left.mpr fun _ hz hz' =>
    Finset.disjoint_left.mp h (subset_edgeNeighbourhood _ (Finset.mem_image_of_mem Prod.fst hz))
      (subset_edgeNeighbourhood _ (Finset.mem_image_of_mem Prod.fst hz'))

theorem Period.product (P : Period) (h : Disjoint (incidentSites s) (incidentSites t))
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ) :
    ∀ᶠ v in limits, ∀ x y,
      ratio (P.K v) (P.present v X) x y * ratio (P.K v) (P.present v Y) x y =
        ratio (P.K v) (P.present v X * P.present v Y) x y := by
  have h₀ : ∀ᶠ v in limits,
      Set.InjOn (sectionAt (P.a v.1)) (↑(incidentSites s ∪ incidentSites t)) :=
    eventually_curry_iff.mpr ((P.section_inj _).mono fun _ hi => .of_forall fun _ => hi)
  filter_upwards [P.fits s,P.fits t,h₀] with v hs ht hi
  rw [P.present_eq v hs.1,P.present_eq v ht.1]
  apply ratio_matrixPeriod_mul _ _ (hs.2.mono (subset_edgeNeighbourhood _))
  refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h₁
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp (period_subset _ _ h₂)
  have hx' : x ∈ incidentSites s := subset_edgeNeighbourhood _ hx
  have hxy := hi (Finset.mem_union_left _ hx') (Finset.mem_union_right _ hy) (he.trans he'.symm)
  exact Finset.disjoint_left.mp h hx' (hxy.symm ▸ hy)

theorem tile_width_tendsto (k : ℕ) :
    Tendsto (fun j : ℕ => (period (2*2^j) k).val) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun j => ?_) tendsto_id
  exact Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left (2^j) (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))

/-- The sequence of spatial periods used by the two chessboard iterations. -/
def tile (k l : ℕ) (a : Sweep.Site) : Period where
  b j := period (2*2^j) k
  d j := period (2*2^j) l
  a _ := sectionAt 0 a
  hb := tile_width_tendsto k
  hd := tile_width_tendsto l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
