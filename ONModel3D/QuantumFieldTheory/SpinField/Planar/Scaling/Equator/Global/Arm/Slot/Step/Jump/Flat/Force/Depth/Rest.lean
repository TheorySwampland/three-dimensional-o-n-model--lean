module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Stem
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {T R H L a : ℝ}

theorem rest_le (hs : Submodular S) (ht : TranslationInvariant S)
    (hr : 0 < R) (ha : 0 < a) (hT : a < T) (hl : R < L) :
    charge S (rest T R a) (cutD T L ∪ endBlock R a) (cutZ H R L) ≤
      charge S (Erase.Y (T-a/2) (a/2) R)
        (Erase.D_H (T-a/2) (a/2) (a/2) 0 R L) (Erase.U (a/2) (H+a/2) R L) := by
  have hz := window_cutZ H R L hr
  have hw := window_rest T R ha
  have hd := (window_cutD T L).union (window_endBlock R a)
  have hv := window_flank R H L
  have he : cutZ H R L ∪ flank R H L = flank R H L := by
    exact union_eq_self_of_subset_left fun z hz =>
      ⟨⟨by linarith only [hr,hz.1.1],hz.2⟩,hz.1.2.1.le,hz.1.2.2⟩
  have hc : Disjoint (rest T R a) (flank R H L) := by
    apply disjoint_left.mpr
    exact fun _ h h' => h'.2.1.not_gt (h.2.2.trans (neg_neg_of_pos ha))
  have hcmi := Slot.chain S hw hd hz hv
  rw [he] at hcmi
  refine (le_trans (le_add_of_nonneg_right (Slot.charge_nonneg hs hw hv hc)) hcmi.ge).trans_eq ?_
  refine rigid_charge ht (turn_rigid a) hw hd hv
    (Erase.window_Y ..) (Erase.window_D_H ..) (Erase.window_U ..) ?_ ?_ ?_
  · filter_upwards with z
    simp only [rest,turn,Erase.Y,mem_ofPred_eq,mem_Ioc,mem_Ioo,mem_Ico]
    grind
  · filter_upwards with z
    simp only [cutD,D,endBlock,turn,Erase.D_H,Erase.D,Erase.height,mem_inter_iff,mem_union,
      mem_ofPred_eq,mem_Ioc,mem_Ico]
    split <;> grind
  filter_upwards with z
  simp only [flank,turn,Erase.U,mem_ofPred_eq,mem_Ioo,mem_Ico]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth
end
