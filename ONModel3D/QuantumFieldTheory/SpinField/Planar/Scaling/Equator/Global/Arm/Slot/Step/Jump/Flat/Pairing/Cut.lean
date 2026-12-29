module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Redundancy
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R W M H e : ℝ}

theorem south_loss (S : Finset Sweep.Site → ℝ) {V : Set ℂ} (hv : Sweep.Window V)
    {l r a c : ℝ} (heq : lower l r H ∪ V = lower a c H) (R e : ℝ) :
    charge S (bar R e) (lower l r H) V =
      south S R e l r H - south S R e a c H := by
  rw [Slot.charge_eq S (window_bar ..) (window_lower ..) hv,union_assoc,heq,south,south]
  ring

theorem cut (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S)
    (hr : 0 < R) (hw : R < W) (hm : W < M) (he : 0 < e) (hh : 0 < H) :
    south S R e W W H - south S R e M M H ≤
      south S R e W M H + south S R e M W H - 2 * south S R e M M H +
      (charge S (left W M H) (bottom W H) (right W M H) -
        charge S (left W M (H+e)) (bottom W (H+e)) (right W M (H+e))) +
      2 * charge S (Erase.Y M R e) (Erase.D_H M R R 0 e H) (Erase.U R M e H) := by
  have h := Redundancy.nested (window_left W M H) (window_right W M H)
    (window_bottom W H) (window_bar R e) (window_west R W e) (window_east R W e)
    (window_west W M e) (window_east W M e) hs.submod
    (by
      refine disjoint_left.mpr ?_
      intro z
      simp only [left,right,west,east,mem_union,mem_inter_iff,mem_ofPred_eq]
      grind)
    (window_right R W H) (window_left R W H)
    inter_subset_left inter_subset_left
    (disjoint_left.mpr (by
      intro z
      simp only [right,west,mem_union,mem_inter_iff,mem_ofPred_eq]
      grind))
    (disjoint_left.mpr (by
      intro z
      simp only [left,east,mem_union,mem_inter_iff,mem_ofPred_eq]
      grind))
  have h₀ := whole hm H
  have hl := left_lower (hr.trans hw) hm H
  have ht := right_lower (hr.trans hw) hm H
  have hwb : lower W W H ∪ (left W M H ∪ right W M H) = lower M M H := by
    rw [lower_same,lower_same,h₀]
  have hl' : lower W M H ∪ left W M H = lower M M H := by
    rw [← ht,union_assoc,union_comm (right W M H),h₀,lower_same]
  have hr' : lower M W H ∪ right W M H = lower M M H := by
    rw [← hl,union_assoc,h₀,lower_same]
  rw [displaced hs.translate hw hm he hh,erase_left hs.translate hr hw hm he hh,
    erase_right hφ hs.translate hr hw hm he hh,ht,hl] at h
  have h₁ := south_loss S ((window_left ..).union (window_right ..)) hwb R e
  rw [lower_same W H] at h₁
  rw [h₁,south_loss S (window_left ..) hl' R e,south_loss S (window_right ..) hr' R e] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
