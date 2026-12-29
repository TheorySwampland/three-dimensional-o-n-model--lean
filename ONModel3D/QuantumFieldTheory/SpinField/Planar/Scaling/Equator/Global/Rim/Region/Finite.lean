module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region.Boundary

/-! The same angular record is used on both sides of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace SlitWide

open UniqueCFT.Entropy.Partition
open Arm.Opening.Finite

variable {q s R c : ℝ} {A C T : Set ℂ}
  (d : SlitWide q s R A C T) (ω : Circle × ℂ)

theorem pointwise (hs : 0 < s) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hcost : ∀ᶠ n in atTop, Region.Bound q s R c d.o ω (d.support ω) n) :
    ∀ᶠ n in atTop,
      cmi (Plane.record n ∅) (sites ω A) (sites ω C) (sites ω T) ≤
        3*(c*(R/s)^2) +
        fee (Plane.record n ∅) (sites ω (d.left.lip q))
          (sites ω (d.left.high q)) (sites ω d.left.low) +
        fee (Plane.record n ∅) (sites ω (d.right.lip q))
          (sites ω (d.right.high q)) (sites ω d.right.low) := by
  have hr := d.span
  rw [norm_sub_rev] at hr
  filter_upwards [hcost,Plane.Limit.eventually_layer (sites ω A),
    Plane.Limit.eventually_layer (sites ω T),Plane.Limit.eventually_layer (sites ω C),
    d.left.cap d.right hs hu d.span ha hc ht ω (d.keep ω),
    d.right.cap d.left hs hu hr ha hc ht ω (d.keep ω)] with n h hA hT hC hl hr'
  have hAT := sites_disjoint ha ht d.hAT ω
  have hAC := sites_disjoint ha hc d.hAC ω
  have hTC := sites_disjoint ht hc d.hTC ω
  have hYY := d.marked_subset ω
  have hY : d.a ω ∪ d.b ω ⊆ sites ω C := hYY.trans Finset.sdiff_subset
  have hWY : Disjoint (sites ω d.W) (d.a ω ∪ d.b ω) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hYY hj)).2 hi
  have hU := d.endPart_subset ω
  have ext := d.extent_at ω ha hc
  refine Cut.two (K₂ := d.other ω) (Y₁ := d.a ω) (Y₂ := d.b ω)
    (c := c*(R/s)^2) (Plane.record_law n) hA hT hC hAT hAC hTC (d.wall_subset ω hc)
    (d.key_subset ω hc) rfl (d.left_subset ω) (d.right_subset ω)
    (d.left.record_disjoint d.right hs hu d.span ω (d.keep ω)) hU ?_ ?_ ?_ hl hr'
  · exact h _ _ _ Finset.subset_union_left (Finset.union_subset hT
      ((d.other_subset ω).trans hC)) (Finset.empty_subset _)
      (by simp) (by simp) (fun i hi => ext i (Finset.mem_union_left _ hi))
      (fun _ hi _ hj => d.cross_distance ω ha hc ht hi hj)
  · refine h _ _ _ (Finset.sdiff_subset.trans Finset.subset_union_right)
      Finset.sdiff_subset (hY.trans hC) (hWY.mono_left Finset.sdiff_subset) ?_
      (fun i hi => ext i (Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1))
      (fun _ hi _ hj => d.outer_distance ω hc ht hi (Finset.mem_sdiff.mp hj).2)
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (hY hj))
  refine h _ _ _ (hU.trans Finset.subset_union_right)
    (Finset.union_subset (Finset.union_subset hA hT)
      (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hC))) (hY.trans hC)
    (hWY.mono_left hU) ?_ (fun i hi => ext i (Finset.mem_union_right _ (hU hi)))
    (fun _ hi _ hj => d.inner_distance ω hs hu ha hc ht hi hj)
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨hAC.mono_right hY,hTC.mono_right hY⟩,
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hi).2 hj⟩

end SlitWide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
