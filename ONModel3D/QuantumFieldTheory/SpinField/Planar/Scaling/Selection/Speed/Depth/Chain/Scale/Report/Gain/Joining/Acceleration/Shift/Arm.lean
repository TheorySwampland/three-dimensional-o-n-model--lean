module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every radial arm, with arbitrarily many marks, fits after
any displacement of sup norm at most one sixth. The extension
of the shift therefore has no effect on these terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Network.Flow Network.Flow.Slot MeasureTheory
open QFTInfra.Foundation (Point radius)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (translate shift measurable_translate translate_price
  center_shift first_shift last_shift hole_shift)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    {h : Room F u η γ} {b : Point 2}

variable (h : Room F u η γ)

theorem inside (h : Room F u η γ) (hb : ‖b‖ ≤ 1/6) (x : Local F u) (n : ℕ) :
    ValidLocal F u (translate b (Slot.arm F n x.val)) := by
  have hB := F.ratio.property
  have hz : 1/6 ≤ u - ‖b‖ := by linarith only [h.lower,hb]
  have ht : 6 * F.protect < F.ratio.val := by
    nlinarith only [h.fit.protect,h.fit.ratio]
  refine valid (valid_arm h.fit h.upper x.property h.lower n) fun i => ?_
  apply lt_of_lt_of_le _ hz
  cases i using Fin.addCases with
  | left i =>
    simp only [Slot.arm,join,Fin.append_left]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      change ‖(0 : Point 2)‖ + F.protect * ((scale F (n+1)).val * F.ratio.val^n) < 1/6
      rw [norm_zero,zero_add,scale_val,pow_succ,mul_inv,mul_right_comm,
        inv_mul_cancel₀ (pow_pos hB _).ne',one_mul,← div_eq_mul_inv,div_lt_iff₀ hB]
      linarith only [ht]
  | right i =>
    simp only [Slot.arm,join,Fin.append_right]
    let a := scale F (n+1)
    change ‖(Item.scale a (x.val.2 i)).center‖ + F.protect *
      (Item.scale a (x.val.2 i)).last F.ratio.val < 1/6
    rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg a.property.le,
      mul_left_comm F.protect,← mul_add]
    refine (mul_lt_mul_of_pos_left (x.property.2.2 i) a.property).trans_le ?_
    have he : (6:ℝ) ≤ F.ratio.val^(n+1) :=
      (show 6 ≤ F.ratio.val by linarith only [ht,h.fit.protect]).trans
        (le_self_pow₀ F.ratio_ge (Nat.succ_ne_zero n))
    refine (mul_le_of_le_one_right a.property.le (h.upper.le.trans (by norm_num))).trans ?_
    unfold a
    rw [scale_val,one_div]
    exact inv_anti₀ (by norm_num) he

theorem label_arm (hb : ‖b‖ ≤ 1/6) (x : Local F u) (n : ℕ) :
    (label b (armLabel h.fit h.upper h.lower n x)).val = translate b (Slot.arm F n x.val) := by
  change image b (armLabel h.fit h.upper h.lower n x) = _
  exact ite_eq_left (inside h hb x n)

theorem moved_advance (hb : ‖b‖ ≤ 1/6) (x : Local F u) (n : ℕ) :
    move b (h.advance n (point η x)) =
      γ^(n+1) • point η ⟨translate b (Slot.arm F n x.val),inside h hb x n⟩ := by
  rw [h.advance_point,map_smul,point_move]
  exact congrArg (fun z : Local F u => γ^(n+1) • point η z) (Subtype.ext (label_arm h hb x n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
