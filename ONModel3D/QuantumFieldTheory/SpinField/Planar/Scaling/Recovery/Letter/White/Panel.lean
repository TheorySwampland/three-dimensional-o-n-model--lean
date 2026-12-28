module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Panel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Sides

/-! # Information of the unreduced white tables on the two sides -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse Block
open UniqueCFT.Entropy

variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I}
    {ν : Grid.Law} {c v : Site} {L : ℕ} {M d : ℝ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Test ν M d c L v C A B w Y)

include h

theorem Test.support_inside (e : Bool) :
    (Y e).support ⊆ Band.domain c L v := by
  intro x hx
  rw [h.support] at hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover i hi)

theorem Test.info_merge (e : Bool) (μ : Grid.Law) (S U V : Finset Site) :
    trueInfo μ S U V (point C (if e then B else A) w) ≤
      trueInfo μ S U V (Register.signal (Y e) (boxSum ν (width L))) := by
  let D := if e then B else A
  let b := fun x : ↥(Y e).support => Real.sqrt ((Y e).weight x / boxSum ν (width L))
  have hh (p : Row C D) : site C D p ∈ (Y e).support := by
    rw [h.support]
    exact mem_biUnion.mpr ⟨p.1.val,p.1.property,p.2.property⟩
  have hy (x : ↥(Y e).support) : ∃ p : Row C D, site C D p = x.val ∧ b x = amp C D w p := by
    have hx : x.val ∈ D.biUnion C := (h.support e).le x.property
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    refine ⟨⟨⟨i,hi⟩,⟨x.val,hx'⟩⟩,rfl,?_⟩
    change Real.sqrt ((Y e).weight x / _) = w i
    rw [h.weight e i hi _ hx', Real.sqrt_sq (h.positive i).le]


  refine Pulse.info_merge (site C D) (amp C D w) (Y e).support b hh ?_ ?_ μ S U V
  · intro x
    obtain ⟨p,_,he⟩ := hy x
    rw [he]
    exact h.positive _
  intro x
  obtain ⟨p,hp,he⟩ := hy x
  rw [he, Finset.sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_univ _,hp⟩)]
  intro q hq hn
  exact (hn (site_injective h.cells ((mem_filter.mp hq).2.trans hp.symm))).elim

variable {J : Finset Site}

theorem Test.inner_info (hJ : J ∈ pinsets v) :
    trueInfo (law (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)
      (point C A w) ≤ Band.info ν c L v J false (Y false) := by
  have ht : tile c L v ⊆ Band.domain c L v :=
    Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))
  refine (h.info_merge false _ _ _ _).trans ?_
  exact trueInfo_bound (y := center c L v) (B := width L) (Y := Y false) (boxSum ν (width L))
    (width_pos L) (Band.pins_subset c L hJ) ht sdiff_subset (h.support_inside false)
    (Block.tile_distant c L v)

theorem Test.outer_info (hJ : J ∈ pinsets v) :
    trueInfo (law (center c L v) (5 * width L)) (region c L J) (ring c L v) (centralBox c L v)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
