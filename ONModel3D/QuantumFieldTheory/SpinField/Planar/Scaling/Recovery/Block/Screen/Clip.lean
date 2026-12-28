module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Markov

/-! At a single cube, discard the observations at exterior sites
by paying the true wall. Both true pins and the common white panel
are restricted before evaluating the information. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)

variable {ν : Ramp.Channel.State} (T : Table ν)
  {P Q V J B : Finset Site} {A D E : Finset Label}

variable {X : ℝ} {c : Site} {r : ℕ}

theorem neighborhood_cover (V : Finset Site) :
    neighborhood V ⊆ neighborhood V \ V ∪ V := by
  intro i hi
  by_cases h : i ∈ V
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)

private theorem split_set (J V : Finset Site) : J ∩ V ∪ (J \ V) = J := by
  ext x
  simp only [mem_union,mem_inter,Finset.mem_sdiff]
  tauto

theorem divided (J V : Finset Site) (Y : Panel) :
    ∃ E : Finset Label, Disjoint V (sites E) ∧
      truth J ∪ Y.read = truth (J ∩ V) ∪ (clip Y V).read ∪ E := by
  let R : Panel := ⟨Y.support \ V,Y.weight⟩
  refine ⟨truth (J \ V) ∪ R.read,?_,?_⟩
  · rw [sites_union,sites_truth,sites_read]
    exact disjoint_union_right.mpr ⟨disjoint_sdiff,disjoint_sdiff⟩
  have hp : Y.read = (clip Y V).read ∪ R.read := by
    change Y.read = (Y.support ∩ V).image (fun i => Sum.inr (i, Y.weight i)) ∪
      (Y.support \ V).image (fun i => Sum.inr (i, Y.weight i))
    rw [← image_union,split_set]
    rfl
  rw [hp,show truth J = truth (J ∩ V) ∪ truth (J \ V) by rw [← truth_union,split_set]]
  ac_rfl

theorem one (hν : IsFreeBoundaryState betaChi ν)
    (hb : Disjoint (move c (box (2*r))) B) (Y : Panel) (J : Finset Site) (X : ℝ) :
    cmi (Ramp.White.table hν X).H (truth B) (Y.read ∪ truth J) (truth (move c (box r))) ≤
      cost ν X c r (J ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) := by
  obtain ⟨E,hE,h⟩ := divided J (move c (box (2*r))) Y
  have hp : move c (box r) ⊆ move c (box (2*r)) :=
    map_subset_map.mpr (Cut.box_subset (by omega))
  rw [cmi_symm,union_comm Y.read,h]
  exact localize (Ramp.White.table hν X) hν hp hb (neighborhood_cover _)
    (disjoint_sdiff.mono_left hp) hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
