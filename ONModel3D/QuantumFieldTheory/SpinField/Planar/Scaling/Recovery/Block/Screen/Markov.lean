module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut

/-! A separating spin record remains sufficient after arbitrary local
white observations on both sides. Only the support of the remaining
labels enters the argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)

variable {ν : Ramp.Channel.State} (T : Table ν)
  {P Q V J B : Finset Site} {A D E : Finset Label}


theorem through (hd : Disjoint P V) (ha : sites A ⊆ V) (hb : sites E ⊆ V) :
    cmi T.H (truth P) (D ∪ A) E ≤ cmi T.H (truth P) D (truth V) := by
  have hs : Disjoint (truth P) A := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hd ((sites_truth P).subset (mem_image_of_mem _ hx))
      (ha (mem_image_of_mem _ hy))
  apply Ramp.process T.ssa (truth_disjoint hd) hs
  apply T.private_channels
  rw [sites_union]
  exact fun i hi => mem_union_right _ ((Ramp.mem_truth _ _).mpr (union_subset ha hb hi))

theorem frozen (hν : IsFreeBoundaryState betaChi ν) (hp : P ⊆ V)
    (hq : Disjoint V Q) (hn : neighborhood V ⊆ J ∪ V) (D : Finset Label) :
    cmi T.H (truth P) (truth J ∪ D) (truth Q) ≤ 0 := by
  let L := D.filter fun l => Sum.elim id Prod.fst l ∈ V
  let R := D \ L
  let W := sites R ∪ Q
  have hl : sites L ⊆ V := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hr : Disjoint V (sites R) := by
    apply disjoint_right.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    exact fun h => hb (mem_filter.mpr ⟨ha,h⟩)
  have he : D = R ∪ L := (sdiff_union_of_subset (filter_subset _ D)).symm
  have hw : Disjoint V W := disjoint_union_right.mpr ⟨hr,hq⟩
  rw [cmi_symm,he,← union_assoc]
  apply (through T hq.symm hl (by rw [sites_truth]; exact hp)).trans
  rw [cmi_symm]
  apply (through T hw subset_union_left (by rw [sites_truth]; exact subset_union_right)).trans
  exact (T.exact_cost V W J).trans_le (Ramp.cut hν hw hn).le

theorem barrier (hν : IsFreeBoundaryState betaChi ν) (hp : P ⊆ V)
    (hq : Disjoint V Q) (hn : neighborhood V ⊆ J ∪ V) (hj : Disjoint P J)
    (D : Finset Label) :
    cmi T.H (truth P) D (truth Q) ≤ cmi T.H (truth P) D (truth J) := by
  have h := Ramp.reveal T.ssa (truth_disjoint hj) (truth Q) D
  rw [union_comm D] at h
  exact h.trans (add_le_of_nonpos_right (frozen T hν hp hq hn D))

theorem localize (hν : IsFreeBoundaryState betaChi ν) (hp : P ⊆ V)
    (hb : Disjoint V B) (hn : neighborhood V ⊆ Q ∪ V) (hq : Disjoint P Q)
    (he : Disjoint V (sites E)) :
    cmi T.H (truth P) (D ∪ E) (truth B) ≤ cmi T.H (truth P) D (truth Q) := by
  have hw : Disjoint V (sites E ∪ B) := disjoint_union_right.mpr ⟨he,hb⟩
  refine (through T (hw.mono_left hp) subset_union_left
    (E := truth B) (by rw [sites_truth]; exact subset_union_right)).trans ?_
  exact barrier T hν hp hw hn hq D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
