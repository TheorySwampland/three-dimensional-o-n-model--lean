module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment
import Mathlib.Tactic.Ring

/-! The exterior word of the second period encloses each marked
arm of the first. Its unit need only lie on the first period lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Slot (scale scale_val shrinkBy Placement)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Flow.Frame (unit)

variable {κ κ' : Type} {F : Frame κ} {H : Frame κ'} {u : ℝ}

theorem tuned_top (p : Placement H u) {d : ℕ} (hd : H.period = F.period^d)
    (i : Fin H.ends.count) : F.Tuned (H.topWord i unit.2) := by
  obtain ⟨k,hk⟩ := p.lattice
  intro j
  apply Slot.tuned_of_power F (p := (d:ℤ) * k)
  change H.ends.unit.val * 1 = _
  rw [zpow_mul,zpow_natCast,← hd,mul_one,hk]

theorem shrink_low (F : Frame κ) (i : Fin F.ends.count) (r : Spacing) :
    shrinkBy r (F.lowWord i) = (F.ends.inner i).at F.ends.unit (0,r) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  apply congrArg Sum.inl
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change r.val • ((0 : Point 2) + (1:ℝ) • (F.ends.inner i).point j) =
      0 + r.val • (F.ends.inner i).point j
    rw [one_smul,zero_add,zero_add]
  · change r.val * (F.ends.unit.val * 1) = F.ends.unit.val * r.val
    rw [mul_one,mul_comm]

theorem scale_step (F : Frame κ) (n : ℕ) :
    (scale F (n+1)).val = (scale F n).val * F.ratio.val⁻¹ := by
  rw [scale_val,scale_val,pow_succ,mul_inv]

theorem scene (h : Fit F) (g : Fit H) (hA : F.protect = H.protect)
    (i : Fin H.ends.count) (j : Fin F.ends.count) (n : ℕ) :
    Scene F.protect F.ratio.val (0,scale F n) n (H.topWord i unit.2)
      (shrinkBy (scale F (n+1)) (F.lowWord j)) := by
  have ho (k : Fin (H.topWord i unit.2).1) :
      1 + F.protect * ((H.topWord i unit.2).2 k).last F.ratio.val <
        radius (((H.topWord i unit.2).2 k).center - 0) := by
    rw [hA]
    exact g.upper i unit.2 k
  let w := shrinkBy (scale F (n+1)) (F.lowWord j)
  have hi (k : Fin w.1) : radius ((w.2 k).center - 0) + F.protect * (w.2 k).last F.ratio.val <
      (scale F n).val / F.protect := by
    let a := scale F (n+1)
    change radius ((Item.scale a ((F.lowWord j).2 k)).center - 0) +
      F.protect * (Item.scale a ((F.lowWord j).2 k)).last F.ratio.val < _
    rw [sub_zero,Item.center_scale,Item.last_scale,Stress.Geometry.radius_smul a.property.le,
      mul_left_comm F.protect,← mul_add]
    have hl := h.lower j k
    rw [sub_zero] at hl
    refine (mul_lt_mul_of_pos_left hl a.property).trans_le ?_
    rw [mul_one,show a.val = _ from scale_step F n,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h.pos h.ratio_ge) (scale F n).property.le
  have he := (div_le_self (scale F n).property.le h.one).trans (Slot.scale_le_one F n)
  refine ⟨H.topWord_plain _ _,?_,?_,?_,FreePair.separated (q := unit) ho
    (fun k => (hi k).trans_le he),?_,fun _ => hi⟩
  · rw [shrink_low]
    exact Pattern.plain _ _ _
  · rw [hA]
    exact (g.outer i).legal _
  · rw [shrink_low]
    exact (h.inner j).legal _
  intro hn k
  refine (add_le_add_left ?_ _).trans_lt (ho k)
  change F.protect * ((scale F n).val * F.ratio.val^(n-1)) ≤ 1
  cases n with
  | zero => exact absurd rfl hn
  | succ n =>
    rw [Nat.succ_sub_one,scale_val,pow_succ,mul_inv,mul_right_comm _ F.ratio.val⁻¹,
      inv_mul_cancel₀ (pow_pos F.ratio.property n).ne',one_mul,← div_eq_mul_inv]
    exact (div_le_one F.ratio.property).mpr h.ratio_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
