module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Price
import Mathlib.Tactic.FieldSimp

/-! A normalized density for a precomputed local action. Its provisional sphere is removed before inserting the measured graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Acceleration.Start.Local (site site_measurable)
variable {T : Tuning κ} {b : ℝ} {η : Wide} {y : Network.Volume.Space}
    {S : Set Network.Volume.Space} {B : Kernel}

def share (F : Frame κ) (d : ℝ) (p : Place) :=
  min p.2.2.2.val 2 ^ 3 * (Slot.price F p.1.val p.2.1 / carry F false p) * d

theorem share_measurable (F : Frame κ) (d : ℝ) : Measurable (share F d) :=
  ((((measurable_subtypeVal.comp measurable_snd.snd.snd).min measurable_const).pow_const 3).mul
    ((price_meas F false measurable_fst measurable_snd.fst).div
      (measurable_carry F false))).mul_const d

theorem share_bound (F : Frame κ) (d : ℝ) (p : Place) :
    |share F d p| ≤ 2^3 * eraseCost F * |d| := by
  have hq : 0 < min p.2.2.2.val 2 := lt_min p.2.2.2.property two_pos
  rw [share,abs_mul,abs_of_pos (mul_pos (pow_pos hq _)
    (div_pos (Slot.price_pos ..) (carry_pos ..)))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hq.le (min_le_right ..) _)
    ((div_le_iff₀ (carry_pos F false p)).mpr (erase_price F p.2.1 p.2.2 p.1))
    (div_pos (Slot.price_pos ..) (carry_pos ..)).le (by positivity)) (abs_nonneg _)

def distribute (F : Frame κ) (d : ℝ) : Map Place Words :=
  N.pull (fun p => (p.1,p.2.1)) (share F d) (measurable_fst.prodMk measurable_snd.fst)
    (share_measurable F d)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2^3) (eraseCost_pos F).le) (abs_nonneg d))
    (share_bound F d)

theorem distribute_norm (F : Frame κ) (d : ℝ) :
    ‖distribute F d‖ ≤ 2^3 * eraseCost F * |d| := N.norm_pull_le ..

theorem distribute_normal (F : Frame κ) (d : ℝ) : Normal (distribute F d) :=
  normal_pull _ _ _ _

theorem distribute_at (d : ℝ) (f : Table.Map Words) (p : Place) :
    distribute F d f p = share F d p * f (p.1,p.2.1) := rfl

theorem share_balance (d s : ℝ) (p : Place) :
    carry F false p * (share F d p * s) =
      (min p.2.2.2.val 2 ^ 3 * d) * (Slot.price F p.1.val p.2.1 * s) := by
  have hp := (carry_pos F false p).ne'
  rw [share]
  field_simp

theorem share_paid (hb : Bulk.Size F u r b) (d s : ℝ)
    (E : Set (Flow.Family × Network.Volume.Space)) (h : (w,y) ∈ Bulk.domain F T ∩ E) :
    Bulk.weight F T b a E w y * (share F d (Bulk.point F T b a w y) * s) = d * s := by
  have hl : (Bulk.ball F T b w y).2.val ≤ 2 :=
    (Acceleration.Start.Local.tone_le F (Bulk.bound_one F T) hb.positive w y).trans
      ((Acceleration.Start.Local.cap_le b w y).trans hb.small)
  have hp := (carry_pos F false (Bulk.point F T b a w y)).ne'
  have hq := (Bulk.ball F T b w y).2.property.ne'
  have hr := (Slot.price_pos F a.val w).ne'
  rw [Bulk.weight,indicator_of_mem h,Bulk.mass,share]
  change ((Bulk.ball F T b w y).2.val^3)⁻¹ *
    (carry F false (Bulk.point F T b a w y) / Slot.price F a.val w) *
    (min (Bulk.ball F T b w y).2.val 2 ^ 3 *
      (Slot.price F a.val w / carry F false (Bulk.point F T b a w y)) * d * s) = _
  rw [min_eq_left hl]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
