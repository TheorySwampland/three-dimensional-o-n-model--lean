module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Edit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform cutoff estimates for deleting a mark and refining all the touched legs. The latter includes the inverse powers from the refinement rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Start.Contact (fixed)

def dropCost (F : Frame κ) := Start.Contact.cost F 1 1

def refinement (F : Frame κ) (T : Tuning κ) :=
  (F.finer T.finer).val⁻¹^T.depth *
    Start.Contact.cost F 0 (gapRate F.ratio.val * (T.depth * changeFee (F.finer T.finer)))

theorem dropCost_pos (F : Frame κ) : 0 < dropCost F := Contact.cost_pos _ _ _

theorem refinement_pos (F : Frame κ) (T : Tuning κ) : 0 < refinement F T :=
  mul_pos (pow_pos (inv_pos.mpr (F.finer T.finer).property) _) (Contact.cost_pos _ _ _)

theorem hold_drop_loss (keep : Bool) (q : Flow.Sphere) (hc : Room.Cut F.protect F.ratio.val w s n a) :
    Bill.Loss 1 0 1 (fixed F (hold keep q (unmark F.ratio.val F.ratio.property s w))) (fixed F (hold keep q w)) := by
  let v := unmark F.ratio.val F.ratio.property s w
  have hd : Below F.ratio.val (hold keep q v) (hold keep q w) := by
    cases keep
    · exact hc.before
    exact hc.before.pad q
  have h₁ : v.1 ≤ w.1 + 1 := hc.sizes.2
  have h₂ : w.1 ≤ v.1 + 1 := hc.sizes.1
  have hs : (hold keep q v).1 ≤ (hold keep q w).1 + 1 := by
    rw [hold_card,hold_card]; omega
  have hh : (hold keep q w).1 ≤ (hold keep q v).1 + 1 := by
    rw [hold_card,hold_card]; omega
  have hm : count (hold keep q v).2 + 1 = count (hold keep q w).2 := by
    rw [hold_count,hold_count]
    unfold v
    rw [unmark,count_join]
    exact hc.count
  refine ⟨hs,hh,hm.ge,?_⟩
  change Slot.size F (hold keep q v) ≤ Slot.size F (hold keep q w) + 1
  have ht := Nat.cast_le (α := ℝ) |>.mpr hs
  have hp := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_succ_le hm.le)
  rw [Nat.cast_add,Nat.cast_one] at ht
  rw [Slot.size,Slot.size]
  linarith only [ht,hp,mul_le_mul_of_nonneg_left (hd.gap 2) (gapRate_pos F.ratio.val).le]

theorem drop_price (hc : Room.Cut F.protect F.ratio.val w s n a) (η : Wide) :
    Slot.price F η.val (unmark F.ratio.val F.ratio.property s w) ≤
      dropCost F * Slot.price F η.val w := by
  have hh := Contact.compare ((hold_drop_loss false s hc).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)) η
  simpa only [abs_one,one_mul,Bill.limit,dropCost,Start.Contact.cost,hold,Bool.cond_false] using hh

theorem drop_pad (hc : Room.Cut F.protect F.ratio.val w s n a) (q : Flow.Sphere) (η : Wide) :
    Slot.price F η.val (pad (unmark F.ratio.val F.ratio.property s w) q) ≤
      dropCost F * Slot.price F η.val (pad w q) := by
  have hh := Contact.compare ((hold_drop_loss true q hc).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)) η
  simpa only [abs_one,one_mul,Bill.limit,dropCost,Start.Contact.cost,hold,Bool.cond_true] using hh

theorem hold_refine_price (keep : Bool) (h : Margins F T) (hf : Fit F) (hw : Carrier F b r X w) (hb : b ≤ 1)
    (he : Entry F.protect F.ratio.val q (F.finer T.finer) w) (η : Wide) :
    (F.finer T.finer).val⁻¹^(touching F.protect (w,q)-1) *
      Slot.price F η.val (hold keep q (each (Flow.yield F.protect (F.finer T.finer)) q w)) ≤
        refinement F T * Slot.price F η.val (hold keep q w) := by
  obtain ⟨S,hg,hs⟩ := h.grid
  let V := selected (Touches F.protect) q w
  let t := F.finer T.finer
  have hn : V.card ≤ T.depth := (he.count hg (of_fit hf)).trans_eq hs.symm
  have hv (i : Fin w.1) (hi : i ∈ V) : (w.2 i).marks = 0 :=
    (show (q,w.2 i) ∈ Touches F.protect from (Finset.mem_filter.mp hi).2).1
  have hd := (edit_gap keep q hw hf hb he.small V hv).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (change_pos he.small).le))
  have hl : Bill.Loss 0 0 (gapRate F.ratio.val * (T.depth * changeFee t))
      (fixed F (hold keep q (edit w t V))) (fixed F (hold keep q w)) := by
    have hi : (hold keep q (edit w t V)).1 = (hold keep q w).1 := by
      rw [hold_card,hold_card]; rfl
    have hm : count (hold keep q (edit w t V)).2 = count (hold keep q w).2 := by
      rw [hold_count,hold_count,edit_count]
    refine ⟨hi.le,hi.ge,le_of_eq (congrArg (· + (0:ℕ)) hm.symm),?_⟩
    change Slot.size F (hold keep q (edit w t V)) ≤ Slot.size F (hold keep q w) + _
    rw [Slot.size,Slot.size,hm,show ((hold keep q (edit w t V)).1:ℝ) =
      ((hold keep q w).1:ℝ) from congrArg Nat.cast hi]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (gapRate_pos _).le)).trans_eq
      (by rw [mul_add,← add_assoc])
  have ht := inv_pos.mpr t.property
  have hu : |t.val⁻¹^(V.card-1)| ≤ t.val⁻¹^T.depth := by
    rw [abs_of_pos (pow_pos ht _)]
    exact pow_le_pow_right₀ ((one_le_inv₀ t.property).mpr he.small) ((Nat.sub_le _ _).trans hn)
  have hp := Contact.compare (hl.fixed F.ratio_ge F.cost_pos hu) η
  rw [abs_of_pos (pow_pos ht _),Bill.limit,mul_assoc (t.val⁻¹^T.depth)] at hp
  rw [edit_all]
  exact hp

theorem refine_price (h : Margins F T) (hf : Fit F) (hw : Carrier F b r X w) (hb : b ≤ 1)
    (he : Entry F.protect F.ratio.val q (F.finer T.finer) w) (η : Wide) :
    (F.finer T.finer).val⁻¹^(touching F.protect (w,q)-1) *
      Slot.price F η.val (each (Flow.yield F.protect (F.finer T.finer)) q w) ≤
        refinement F T * Slot.price F η.val w :=
  hold_refine_price false h hf hw hb he η

theorem refine_pad (h : Margins F T) (hf : Fit F) (hw : Carrier F b r X w) (hb : b ≤ 1)
    (he : Entry F.protect F.ratio.val q (F.finer T.finer) w) (η : Wide) :
    (F.finer T.finer).val⁻¹^(touching F.protect (w,q)-1) *
      Slot.price F η.val (pad (each (Flow.yield F.protect (F.finer T.finer)) q w) q) ≤
        refinement F T * Slot.price F η.val (pad w q) :=
  hold_refine_price true h hf hw hb he η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
