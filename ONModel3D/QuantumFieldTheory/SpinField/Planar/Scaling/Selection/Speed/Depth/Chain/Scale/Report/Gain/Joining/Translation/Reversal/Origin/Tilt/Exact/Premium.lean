module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true bounded representative pays the full ordinary cost for every leg. Only marks may require an additional factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact

open Finset Network Network.Flow
open Shield.Spectator.Free (Rate)
open scoped Classical

variable {κ : Type} {F : Frame κ} {α c D H z : ℝ}

def premium (F : Frame κ) (α H : ℝ) := max 1 (α*H / markPrice F.ratio.val)

theorem one_le_premium (F : Frame κ) (α H : ℝ) : 1 ≤ premium F α H := le_max_left _ _

theorem mark_bound (F : Frame κ) (α H : ℝ) :
    α*H ≤ markPrice F.ratio.val * premium F α H := by
  rw [mul_comm (markPrice F.ratio.val),← div_le_iff₀ (markPrice_pos F.ratio.property)]
  exact le_max_right _ _

theorem paid (h : Rate F α c D H z) (θ : Wide) (w : Flow.Family) :
    α ^ Flow.count w.2 * (D^w.1 * H ^ Flow.count w.2) ≤
      Slot.price F θ.val w * premium F α H ^ Flow.count w.2 := by
  have hm := (markPrice_pos F.ratio.property).le
  have hk : 0 ≤ premium F α H := zero_le_one.trans (one_le_premium ..)
  have he : 1 ≤ Real.exp (θ.val * Slot.size F w) :=
    Real.one_le_exp (mul_nonneg θ.nonneg (Acceleration.Start.cost_nonneg ..))
  rw [mul_left_comm,← mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ h.entry h.paid _)
    (pow_le_pow_left₀ (mul_nonneg h.positive.le h.coarse) (mark_bound F α H) _)
    (pow_nonneg (mul_nonneg h.positive.le h.coarse) _) (pow_nonneg F.cost_pos.le _)).trans ?_
  rw [mul_pow,← mul_assoc,Slot.price]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg (pow_nonneg F.cost_pos.le _)
      (pow_nonneg hm _)) he) (pow_nonneg hk _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact
end
