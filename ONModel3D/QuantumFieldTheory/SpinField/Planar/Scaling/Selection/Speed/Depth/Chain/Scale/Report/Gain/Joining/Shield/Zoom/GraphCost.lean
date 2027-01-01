module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordinary graph weight pays for exterior variation. The bounded
field representative uses only the number of legs and marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Network Network.Flow
open Real (exp)
open Frontier.Letter.Pairing (rate complexity)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {η : Wide} {c : ℝ}

def bareCost (F : Frame κ) (w : Flow.Family) :=
  F.cost^w.1 * markPrice F.ratio.val^Flow.count w.2

theorem complexity_le (F : Frame κ) (w : Flow.Family) : complexity w ≤ Slot.size F w :=
  le_add_of_nonneg_right (mul_nonneg (gapRate_pos _).le (Volume.nonneg ..))

theorem bare_high (F : Frame κ) (η : Wide) (w : Flow.Family) :
    bareCost F w ≤ Slot.price F η.val w * exp (-(η.val*complexity w)) := by
  rw [Slot.price,mul_assoc,← Real.exp_add]
  refine le_mul_of_one_le_right ?_ (Real.one_le_exp_iff.mpr ?_)
  · exact mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg (markPrice_pos F.ratio.property).le _)
  linarith only [mul_le_mul_of_nonneg_left (complexity_le F w) η.nonneg]

theorem bare_low (hF : 1 ≤ F.cost) (η : Wide) (c : ℝ) (w : Flow.Family) :
    exp (c*complexity w) ≤ Slot.price F η.val w * exp (rate F c * complexity w) := by
  have hm := markPrice_pos F.ratio.property
  have h₁ : markPrice F.ratio.val ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr F.ratio.property).le _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (pow_le_one₀ (inv_pos.mpr F.ratio.property).le (inv_le_one_of_one_le₀ F.ratio_ge))
  have hcost : 0 ≤ complexity w := by unfold complexity; positivity
  have h₂ : markPrice F.ratio.val ^ Flow.count w.2 ≤ Slot.price F η.val w :=
    (le_mul_of_one_le_left (pow_nonneg hm.le _) (one_le_pow₀ hF)).trans
      ((le_mul_of_one_le_right (mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg hm.le _))
        (Real.one_le_exp_iff.mpr (mul_nonneg η.nonneg (le_trans
          hcost (complexity_le F w))))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
  rw [← Real.exp_log (pow_pos hm (Flow.count w.2)),Real.log_pow,← Real.exp_add,rate]
  have hh : (Flow.count w.2:ℝ) ≤ complexity w := by unfold complexity; exact le_add_of_nonneg_left (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_right hh (Real.log_nonpos hm.le h₁)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
