module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Response
import Mathlib.Tactic.LinearCombination

/-! The sum over depths at one specified template tip is absolutely convergent on a real priced test. The endpoint contraction can therefore be performed before summing the depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000

open Seam.Tip (sample target charge charge_bound scale cost response carrier added)
open Transfer (amount Reads)
variable {c : ℝ} {d : ℕ} {f : Table.Map Flow.Family}
    (hs : Contact.Setup G T u) (hw : Carrier G u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i₀ : Contact.End G) (hc : 1 ≤ c)
    (j₀ : Fin d) (L : Table.Map (Contact.Index d)) (hv : Reads G u r X false p.1 f c V)

include hs hw hm hc in
theorem tip_summable (f : Table.Map Flow.Family) :
    Summable fun n : ℕ => (1/2:ℝ)^n * (L (Seam.Tip.sample j₀ (p,n)) *
      (Seam.Tip.charge T i₀ c (p,n) * f (Seam.Tip.target T i₀ (p,n)))) := by
  have h₀ : (0:ℝ) ≤ 1/2 := by norm_num
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h₀ (by norm_num)).mul_right
      (‖L‖ * (Seam.Tip.cost G T * ‖f‖))) (fun n => ?_)
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg h₀ n),norm_mul,norm_mul,Real.norm_eq_abs (Seam.Tip.charge ..)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (Table.norm_eval_le _ _) ?_
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (pow_nonneg h₀ _)
  exact mul_le_mul (Seam.Tip.charge_bound hs hw hm i₀ hc n) (Table.norm_eval_le _ _)
    (norm_nonneg _) (Seam.Tip.cost_pos ..).le

include hs hw hm hv hc in
theorem tip_series :
    HasSum (fun n : ℕ =>
      Contact.sign i₀ * G.ratio.val^n * L (Seam.Tip.sample j₀ (p,n)) * V (Seam.Tip.target T i₀ (p,n)))
      (Seam.Tip.response T i₀ j₀ L V p) := by
  unfold Seam.Tip.response
  apply Summable.hasSum
  have hp := Slot.price_pos G p.1.val p.2.2
  have ha : Transfer.amount c p.2.2 ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  have ht := ((tip_summable hs hw hm i₀ hc j₀ L f).mul_left
    (Slot.price G p.1.val p.2.2)).mul_left (Transfer.amount c p.2.2)⁻¹
  refine ht.congr fun n => ?_
  rw [inv_mul_eq_iff_eq_mul₀ ha]
  have h₁ := hv _ (Seam.Tip.carrier hs hw hm i₀ n)
  have he : (c⁻¹)^n * (Slot.price G p.1.val (Seam.Tip.target T i₀ (p,n)) * f (Seam.Tip.target T i₀ (p,n))) =
      Transfer.amount c p.2.2 * V (Seam.Tip.target T i₀ (p,n)) :=
    (congrArg ((c⁻¹)^n * ·) h₁).trans
      (Local.new_marks (one_pos.trans_le hc) V (Seam.Tip.added hs hw hm i₀ n))
  have hr : (1/2:ℝ)^n * (2*G.ratio.val*c⁻¹)^n = G.ratio.val^n * (c⁻¹)^n := by
    rw [← mul_pow,← mul_pow]
    congr 1
    ring
  change _ * (_ * (_ * (Seam.Tip.scale i₀ c n * Slot.price G p.1.val (Seam.Tip.target T i₀ (p,n)) /
    Slot.price G p.1.val p.2.2 * _))) = _
  rw [Seam.Tip.scale,mul_left_comm (Slot.price G p.1.val p.2.2),mul_left_comm (Slot.price G p.1.val p.2.2),
    ← mul_assoc (Slot.price G p.1.val p.2.2),mul_div_cancel₀ _ hp.ne']
  linear_combination Contact.sign i₀ * L (Seam.Tip.sample j₀ (p,n)) * Slot.price G p.1.val
    (Seam.Tip.target T i₀ (p,n)) * f (Seam.Tip.target T i₀ (p,n)) * hr +
    Contact.sign i₀ * G.ratio.val ^ n * L (Seam.Tip.sample j₀ (p,n)) * he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
