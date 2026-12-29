module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Only the retained condition inside the lips is read. The outer
lattice box is allowed to grow after fixing the position of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace SlitWide

open UniqueCFT.Entropy.Partition

variable {q s R c : ℝ} {A C T : Set ℂ}
  (d : SlitWide q s R A C T) (ω : Circle × ℂ)

def keep := sites ω C \ sites ω d.W

def other := d.keep ω \ sites ω d.K

def a := d.left.record q ω (d.keep ω)

def b := d.right.record q ω (d.keep ω)

def endPart := (sites ω d.W).filter fun i =>
  ‖position ω i - d.left.p‖ < gap q s ∨ ‖position ω i - d.right.p‖ < gap q s

def support := sites ω A ∪ sites ω d.K ∪ sites ω d.W

theorem endPart_subset : d.endPart ω ⊆ sites ω d.W := Finset.filter_subset _ _

theorem left_subset : d.a ω ⊆ d.keep ω := d.left.record_le ..

theorem right_subset : d.b ω ⊆ d.keep ω := d.right.record_le ..

theorem marked_subset : d.a ω ∪ d.b ω ⊆ d.keep ω :=
  Finset.union_subset (d.left_subset ω) (d.right_subset ω)

theorem outside {i : Sweep.Site} (hi : i ∈ sites ω d.W \ d.endPart ω) :
    gap q s ≤ ‖position ω i - d.left.p‖ ∧ gap q s ≤ ‖position ω i - d.right.p‖ := by
  rw [Finset.mem_sdiff,endPart,Finset.mem_filter] at hi
  exact ⟨le_of_not_gt fun h => hi.2 ⟨hi.1,Or.inl h⟩,
    le_of_not_gt fun h => hi.2 ⟨hi.1,Or.inr h⟩⟩

theorem wall_subset (hc : Sweep.Window C) : sites ω d.W ⊆ sites ω C :=
  sites_mono hc.bounded d.hW ω

theorem key_subset (hc : Sweep.Window C) : sites ω d.K ⊆ d.keep ω := by
  rw [keep,← sites_sdiff hc.bounded (hc.bounded.subset d.hW)]
  exact sites_mono (hc.bounded.subset sdiff_subset) d.hK ω

theorem other_subset : d.other ω ⊆ sites ω C :=
  Finset.sdiff_subset.trans Finset.sdiff_subset

theorem extent_at (ha : Sweep.Window A) (hc : Sweep.Window C) :
    ∀ i ∈ d.support ω, ‖position ω i-d.o‖ ≤ 100*R := by
  have hw := hc.bounded.subset d.hW
  have hk := hc.bounded.subset (d.hK.trans sdiff_subset)
  intro i hi
  refine d.extent _ ?_
  simpa only [support,Finset.mem_union,mem_sites ha.bounded,mem_sites hk,mem_sites hw,
    Set.mem_union] using hi

theorem outer_distance (hc : Sweep.Window C) (ht : Sweep.Window T)
    {i j : Sweep.Site} (hi : i ∈ sites ω d.W \ d.endPart ω)
    (hj : j ∉ sites ω T ∪ sites ω C) :
    gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  have hx := d.outside ω hi
  refine d.far _ ((mem_sites (hc.bounded.subset d.hW)).mp (Finset.mem_sdiff.mp hi).1)
    hx.1 hx.2 _ ?_
  simpa only [Finset.mem_union,mem_sites ht.bounded,mem_sites hc.bounded,Set.mem_union] using hj

theorem cross_distance (ha : Sweep.Window A) (hc : Sweep.Window C) (ht : Sweep.Window T)
    {i j : Sweep.Site} (hi : i ∈ sites ω A ∪ sites ω d.K)
    (hj : j ∈ sites ω T ∪ d.other ω) :
    gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  have hw := hc.bounded.subset d.hW
  have hk := hc.bounded.subset (d.hK.trans sdiff_subset)
  refine d.split _ ?_ _ ?_
  · simpa only [Finset.mem_union,mem_sites ha.bounded,mem_sites hk,Set.mem_union] using hi
  simpa only [other,keep,Finset.mem_union,Finset.mem_sdiff,mem_sites ht.bounded,
    mem_sites hc.bounded,mem_sites hw,mem_sites hk,Set.mem_union,Set.mem_sdiff] using hj

theorem inner_distance (hs : 0 < s) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (ht : Sweep.Window T)
    {i j : Sweep.Site} (hi : i ∈ d.endPart ω)
    (hj : j ∈ sites ω A ∪ sites ω T ∪ (d.keep ω \ (d.a ω ∪ d.b ω))) :
    gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hi
  rcases Finset.mem_union.mp hj with he|he
  · refine d.guard _ ((mem_sites (hc.bounded.subset d.hW)).mp hw) _ ?_
    simpa only [Finset.mem_union,mem_sites ha.bounded,mem_sites ht.bounded,
      Set.mem_union] using he
  obtain ⟨hk,hY⟩ := Finset.mem_sdiff.mp he
  have hC := (mem_sites hc.bounded).mp (Finset.mem_sdiff.mp hk).1
  have htest (p : Port s A C T) (hu' : ‖position ω i - p.p‖ < gap q s)
      (he' : j ∉ p.record q ω (d.keep ω)) :
      gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
    by_contra! hh
    have tri := norm_sub_le_norm_sub_add_norm_sub (position ω j) (position ω i) p.p
    rw [norm_sub_rev (position ω j) (position ω i)] at tri
    exact he' (Finset.mem_inter.mpr ⟨hk,(mem_sites (p.window_lip q).bounded).mpr
      (p.near hs hu hC (by linarith only [hu',hh,tri,norm_nonneg (position ω i-p.p)]))⟩)
  exact hx.elim (fun h => htest d.left h (fun hi => hY (Finset.mem_union_left _ hi)))
    (fun h => htest d.right h (fun hi => hY (Finset.mem_union_right _ hi)))

end SlitWide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
