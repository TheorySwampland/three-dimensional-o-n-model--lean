module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local

/-! The chain rule for disclosed cubes works on any resampled
window. Only the local portion of the common panel is charged at a
new centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Equator.Window
open Ramp (Panel Label truth sites)
open UniqueCFT.Entropy (cmi)
open Planar.Recovery.Block (Cover.bounded)
open Planar.Recovery.Block.Screen (clip cost region wall Separates)
open Equator.Prior.Sheet (cube_mono)
open LayerBridge.Surface (InRegion)
open UniqueCFT.Entropy (cmi_symm cmi_chain)
open Planar.Recovery.Block.Screen (divided neighborhood_cover region_mono)
open Ramp (sites_union sites_read sites_truth)
open Ramp.Shell (H H_of_subset)

variable {β X ε : ℝ} {ν : Ramp.Channel.State} {U V J A B D T : Finset Site}
    {Y : Panel} {c : Site} {r : ℕ}

theorem present {E : Finset Label} (ha : A ⊆ U) (hb : B ⊆ U) (he : sites E ⊆ U) :
    cmi (H ν X U) (truth A) E (truth B) = cmi (Ramp.White.H ν X) (truth A) E (truth B) := by
  have h₁ : sites (truth A ∪ E) ⊆ U := by rw [sites_union,sites_truth]; exact union_subset ha he
  have h₂ : sites (E ∪ truth B) ⊆ U := by rw [sites_union,sites_truth]; exact union_subset he hb
  have h₃ : sites (truth A ∪ E ∪ truth B) ⊆ U := by
    rw [sites_union,sites_truth]
    exact union_subset h₁ hb
  rw [cmi,cmi,H_of_subset _ _ h₁,H_of_subset _ _ h₂,H_of_subset _ _ he,H_of_subset _ _ h₃]

private theorem one (hν : InRegion β U ν)
    (hv : neighborhood (move c (box (2*r))) ⊆ U) (hb : Disjoint (move c (box (2*r))) B)
    (hB : B ⊆ U) (hy : Y.support ⊆ U) (hj : J ⊆ U) :
    cmi (H ν X U) (truth B) (Y.read ∪ truth J) (truth (move c (box r))) ≤
      cost ν X c r (J ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) := by
  let V := move c (box (2*r))
  obtain ⟨E,hE,h⟩ := divided J V Y
  have hp : move c (box r) ⊆ V := cube_mono (by omega)
  have h₁ : sites (truth (J ∩ V) ∪ (clip Y V).read) ⊆ neighborhood V := by
    rw [sites_union,sites_truth,sites_read]
    exact (union_subset inter_subset_right inter_subset_right).trans (subset_neighborhood _)
  have h₂ : sites E ⊆ U \ V := by
    have h₀ : sites (truth J ∪ Y.read) ⊆ U := by
      rw [sites_union,sites_truth,sites_read]
      exact union_subset hj hy
    rw [h,sites_union] at h₀
    exact fun i hi => mem_sdiff.mpr ⟨h₀ (mem_union_right _ hi),disjoint_right.mp hE hi⟩
  have h₃ : sites (truth B) ⊆ U \ V := by
    rw [sites_truth]
    exact fun i hi => mem_sdiff.mpr ⟨hB hi,disjoint_right.mp hb hi⟩
  rw [cmi_symm,union_comm Y.read,h]
  exact (Sheet.through hν hv (Subset.refl _) hp h₁ h₂ h₃).trans_eq
    (present (hp.trans (subset_neighborhood _)) sdiff_subset h₁)

theorem inside (hw : ∀ c ∈ T, neighborhood (move c (box (2*r))) ⊆ U) :
    region T r ⊆ U := by
  intro x hx
  obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hx
  exact hw c hc (subset_neighborhood _ (cube_mono (by omega) hy))

theorem chain (hν : InRegion β U ν) (hw : ∀ c ∈ T, neighborhood (move c (box (2*r))) ⊆ U)
    (hb : Disjoint (region T (2*r)) B) (hB : B ⊆ U) (hy : Y.support ⊆ U)
    (hc : ∀ c ∈ T, ∀ W ⊆ T, cost ν X c r
      (region W r ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε) :
    cmi (H ν X U) (truth B) Y.read (truth (region T r)) ≤ T.card * ε := by
  induction T using Finset.induction_on with
  | empty => simp [region,cmi,Ramp.truth]
  | @insert c T hct ih =>
    have he (s : ℕ) : region (insert c T) s = region T s ∪ move c (box s) := by
      rw [region,biUnion_insert,union_comm,region]
    rw [he,disjoint_union_left] at hb
    have hw' := fun y (hy : y ∈ T) => hw y (mem_insert_of_mem hy)
    have h := ih hw' hb.1 fun y hy W hu => hc y (mem_insert_of_mem hy) W
      (hu.trans (subset_insert ..))
    have hi := (one (X := X) hν (hw _ (mem_insert_self ..)) hb.2 hB hy (inside hw')).trans
      (hc c (mem_insert_self ..) T (subset_insert ..))
    rw [he,Ramp.truth_union,cmi_chain,card_insert_of_notMem hct,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact add_le_add h hi

theorem close (hν : InRegion β U ν) (hw : ∀ c ∈ T, neighborhood (move c (box (2*r))) ⊆ U)
    (hs : Separates T r A B D) (hA : A ⊆ U) (hB : B ⊆ U) (hD : D ⊆ U) (hy : Y.support ⊆ U)
    (hc : cmi (H ν X U) (truth B) Y.read (truth (region T r)) ≤ ε) :
    cmi (Ramp.White.H ν X) (truth B) Y.read (truth A) ≤ ε := by
  have h : neighborhood D ⊆ region T r ∪ D :=
    (neighborhood_cover D).trans (union_subset_union hs.1 (Subset.refl _))
  have he : sites Y.read ⊆ U := by rw [sites_read]; exact hy
  have h' := Ramp.reveal (Detect.Window.Ramp.Shell.submodular (hν _ (Subset.refl _)).window X)
    (Ramp.truth_disjoint (hs.2.1.symm.mono_right (region_mono (by omega : r ≤ 2*r))))
    (truth A) Y.read
  rw [← present hB hA he]
  refine h'.trans ((add_le_of_nonpos_right ?_).trans hc)
  rw [union_comm Y.read]
  rcases hs.2.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [cmi_symm]
    exact Detect.Window.Ramp.Shell.frozen hν X hD (inside hw) hi hB hj h he
  exact Detect.Window.Ramp.Shell.frozen hν X hD (inside hw) hi hA hj h he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen
end
