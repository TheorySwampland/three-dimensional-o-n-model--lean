module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Panel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Sides
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Panel

/-! Information of the unreduced overlapping tables on the two sides. Rows
at one site are first combined into a single row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter
open Recovery.Letter.White hiding Test
open scoped ENNReal Classical
open Pulse Block
open UniqueCFT.Entropy

variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I}
    {ν : Grid.Law} {c v : Site} {L : ℕ} {M d : ℝ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Layered ν M d c L v C A B w Y)

include h

theorem Layered.support_inside (e : Bool) :
    (Y e).support ⊆ Band.domain c L v := by
  intro x hx
  rw [h.support] at hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover i hi)

theorem Layered.info_merge (e : Bool) (μ : Grid.Law) (S U V : Finset Site) :
    trueInfo μ S U V (point C (if e then B else A) w) ≤
      trueInfo μ S U V (Register.signal (Y e) (boxSum ν (width L))) := by
  let D := if e then B else A
  let b := fun x : ↥(Y e).support => Real.sqrt ((Y e).weight x / boxSum ν (width L))
  have hh (p : Row C D) : site C D p ∈ (Y e).support := by
    rw [h.support]
    exact mem_biUnion.mpr ⟨p.1.val,p.1.property,p.2.property⟩
  have hsum (x : ↥(Y e).support) : ∑ p with site C D p = x.val, amp C D w p ^ 2 =
      (Y e).weight x / boxSum ν (width L) := by
    rw [h.weight e x x.property]
    refine sum_bij (fun p _ => p.1.val) (fun p hp => ?_) (fun p hp q hq he => ?_)
      (fun i hi => ?_) fun p _ => rfl
    · exact mem_filter.mpr ⟨p.1.property,(mem_filter.mp hp).2 ▸ p.2.property⟩
    · obtain ⟨⟨i,hi⟩,y⟩ := p
      obtain ⟨⟨j,hj⟩,z⟩ := q
      obtain rfl : i = j := he
      exact congrArg (Sigma.mk _) (Subtype.ext
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    · obtain ⟨hi,hx⟩ := mem_filter.mp hi
      exact ⟨⟨⟨i,hi⟩,⟨x.val,hx⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have hp (x : ↥(Y e).support) : 0 < (Y e).weight x / boxSum ν (width L) := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp ((h.support e).le x.property)
    rw [← hsum x]
    exact sum_pos (fun p _ => pow_pos (h.positive _) 2)
      ⟨⟨⟨i,hi⟩,⟨x.val,hx⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine Pulse.info_merge (site C D) (amp C D w) (Y e).support b hh
    (fun x => Real.sqrt_pos.mpr (hp x)) (fun x => ?_) μ S U V
  rw [Real.sq_sqrt (hp x).le]
  exact (hsum x).symm

variable {J : Finset Site}

theorem Layered.inner_info (hJ : J ∈ pinsets v) :
    trueInfo (Block.law (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)
      (point C A w) ≤ Band.info ν c L v J false (Y false) := by
  have ht : tile c L v ⊆ Band.domain c L v :=
    Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))
  refine (h.info_merge false _ _ _ _).trans ?_
  exact trueInfo_bound (y := center c L v) (B := width L) (Y := Y false) (boxSum ν (width L))
    (width_pos L) (Band.pins_subset c L hJ) ht sdiff_subset (h.support_inside false)
    (Block.tile_distant c L v)

theorem Layered.outer_info (hJ : J ∈ pinsets v) :
    trueInfo (Block.law (center c L v) (5 * width L)) (region c L J) (ring c L v) (centralBox c L v)
      (point C B w) ≤ Band.info ν c L v J true (Y true) := by
  have ht : centralBox c L v ⊆ Band.domain c L v :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  have hr : ring c L v ⊆ Band.domain c L v :=
    sdiff_subset.trans (Band.ball_subset_domain (by decide : 4 ≤ 4))
  refine (h.info_merge true _ _ _ _).trans ?_
  simp only [Band.info]
  rw [cmi_symm]
  exact trueInfo_bound (y := center c L v) (B := width L) (Y := Y true) (boxSum ν (width L))
    (width_pos L) (Band.pins_subset c L hJ) hr ht (h.support_inside true)
    (Block.ring_central c L v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
