module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Chain

/-! Reveal each cube with its part of the common true record, then close the separating wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Equator.Window
open Ramp (Panel Label truth sites)
open UniqueCFT.Entropy (cmi)
open Planar.Recovery.Block (Cover.bounded)
open Planar.Recovery.Block.Screen (clip cost region wall Separates)
open Surface.Sheet.Screen (present inside)
open LayerBridge.Surface (InRegion)
open UniqueCFT.Entropy (cmi_symm cmi_chain)
open Planar.Recovery.Block.Screen (divided neighborhood_cover region_mono)
open Ramp (sites_union sites_read sites_truth)
open Ramp.Shell (H H_of_subset)

variable {β X ε : ℝ} {ν : Ramp.Channel.State} {U Z A B D T : Finset Site}
    {Y : Panel} {c : Site} {r : ℕ}

theorem chain (hν : InRegion β U ν) (hw : ∀ c ∈ T, neighborhood (move c (box (2*r))) ⊆ U)
    (hb : Disjoint (region T (2*r)) B) (hB : B ⊆ U) (hy : Y.support ⊆ U) (hz : Z ⊆ U)
    (hc : ∀ c ∈ T, ∀ W ⊆ T, cost ν X c r
      ((Z ∪ region W r) ∩ move c (box (2*r))) (Planar.Recovery.Block.Screen.clip Y (move c (box (2*r)))) ≤ ε) :
    cmi (H ν X U) (truth B) (truth Z ∪ Y.read) (truth (region T r)) ≤ T.card * ε := by
  induction T using Finset.induction_on with
  | empty => simp [region,cmi,Ramp.truth]
  | @insert c T hct ih =>
    have he (s : ℕ) : region (insert c T) s = region T s ∪ move c (box s) := by
      rw [region,biUnion_insert,union_comm,region]
    rw [he,disjoint_union_left] at hb
    have hw' := fun y (hy : y ∈ T) => hw y (mem_insert_of_mem hy)
    have h := ih hw' hb.1 fun y hy W hu => hc y (mem_insert_of_mem hy) W
      (hu.trans (subset_insert ..))
    have hi := (Surface.Sheet.Screen.one (X := X) hν (hw _ (mem_insert_self ..)) hb.2 hB hy (union_subset hz (inside hw'))).trans
      (hc c (mem_insert_self ..) T (subset_insert ..))
    rw [Ramp.truth_union,show Y.read ∪ (truth Z ∪ truth (region T r)) =
      (truth Z ∪ Y.read) ∪ truth (region T r) by ac_rfl] at hi
    rw [he,Ramp.truth_union,cmi_chain,card_insert_of_notMem hct,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact add_le_add h hi

theorem close (hν : InRegion β U ν) (hw : ∀ c ∈ T, neighborhood (move c (box (2*r))) ⊆ U)
    (hs : Separates T r A B D) (hA : A ⊆ U) (hB : B ⊆ U) (hD : D ⊆ U) (hy : Y.support ⊆ U) (hz : Z ⊆ U)
    (hc : cmi (H ν X U) (truth B) (truth Z ∪ Y.read) (truth (region T r)) ≤ ε) :
    cmi (Ramp.White.H ν X) (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε := by
  have h : neighborhood D ⊆ region T r ∪ D :=
    (neighborhood_cover D).trans (union_subset_union hs.1 (Subset.refl _))
  have he : sites (truth Z ∪ Y.read) ⊆ U := by
    rw [sites_union,sites_truth,sites_read]
    exact union_subset hz hy
  have h' := Ramp.reveal (Detect.Window.Ramp.Shell.submodular (hν _ (Subset.refl _)).window X)
    (Ramp.truth_disjoint (hs.2.1.symm.mono_right (region_mono (by omega : r ≤ 2*r))))
    (truth A) (truth Z ∪ Y.read)
  rw [← present hB hA he]
  refine h'.trans ((add_le_of_nonpos_right ?_).trans hc)
  rw [union_comm (truth Z ∪ Y.read)]
  rcases hs.2.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [cmi_symm]
    exact Detect.Window.Ramp.Shell.frozen hν X hD (inside hw) hi hB hj h he
  exact Detect.Window.Ramp.Shell.frozen hν X hD (inside hw) hi hA hj h he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
