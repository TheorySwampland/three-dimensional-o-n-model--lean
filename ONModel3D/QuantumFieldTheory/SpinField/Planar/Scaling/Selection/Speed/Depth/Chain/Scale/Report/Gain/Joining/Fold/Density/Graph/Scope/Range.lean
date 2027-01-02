module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the cost and local position of a physical arm into
bounds in the logarithmic window, allowing a signed extra scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow Real
open Network.Flow.Room (armCost capSize bottom bottom_val)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} (F : Frame κ) {B W : ℝ} {a : ℤ} {q : Sphere} {n : ℕ}

def rateLow (B : ℝ) :=
  |log (F.ends.unit.val/F.ratio.val)| + (1+log F.ratio.val)*B

def rateHigh (B : ℝ) :=
  5 + |armCost F (capSize F)| + 2*B

def armRate (B : ℝ) :=
  max (rateHigh F B) (max (rateLow F B) (B+log 5))

theorem floor (hW : 1 ≤ W) (hn : (n:ℝ) ≤ B*W)
    (hq : exp (-(B*W)) ≤ F.period^a * q.2.val) :
    exp (-(rateLow F B * W)) ≤ F.period^a *
      (F.ends.unit.val/F.ratio.val * (bottom F.ratio q n).2.val) := by
  have hp : 0 < F.ends.unit.val/F.ratio.val := div_pos F.ends.unit.property F.ratio.property
  have hc : 0 < F.ratio.val := F.ratio.property
  have ht := log_le_log (exp_pos _) hq
  rw [log_exp,log_mul (zpow_pos F.period_pos a).ne' q.2.property.ne'] at ht
  rw [bottom_val,← log_le_log_iff (exp_pos _) (mul_pos (zpow_pos F.period_pos _)
    (mul_pos hp (mul_pos (inv_pos.mpr (pow_pos hc _)) q.2.property))),log_exp,
    log_mul (zpow_pos F.period_pos a).ne' (mul_pos hp (mul_pos (inv_pos.mpr (pow_pos hc n)) q.2.property)).ne',
    log_mul hp.ne' (mul_pos (inv_pos.mpr (pow_pos hc n)) q.2.property).ne',
    log_mul (inv_pos.mpr (pow_pos hc n)).ne' q.2.property.ne',log_inv,log_pow]
  unfold rateLow
  linarith only [ht,mul_le_mul_of_nonneg_right hn (log_nonneg F.ratio_ge),
    neg_le_abs (log (F.ends.unit.val/F.ratio.val)),
    le_mul_of_one_le_right (abs_nonneg (log (F.ends.unit.val/F.ratio.val))) hW]

theorem ceiling (hW : 1 ≤ W) :
    5 * exp (B*W) ≤ exp ((B+log 5)*W) := by
  rw [← exp_log (by norm_num : (0:ℝ) < 5),← exp_add,exp_le_exp,log_exp]
  linarith only [le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 5)) hW]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
