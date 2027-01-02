module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Diameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single logarithm at the missing pole measures the ratio
of occupied radius to cap radius. It occurs once per side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open Network.Volume (unitVolume unitVolume_pos)
open QFTInfra.Foundation (Point)
open Real (log)
open Folded (supplement supplement_mono)

variable {κ : Type} {F : Frame κ} {c : Point 2} {r R K : ℝ}

theorem increment {v s : ℝ} (hv : 0 ≤ v) (hs : 1 ≤ s) :
    supplement (v*s) ≤ supplement v + 4^3 * 3 * unitVolume * log s := by
  have hp := zero_lt_one.trans_le hs
  have hl := Real.log_le_log (by positivity : 0 < 4*(v*s)+2)
    (by linarith only [hs] : 4*(v*s)+2 ≤ (4*v+2)*s)
  rw [Real.log_mul (by positivity) hp.ne'] at hl
  unfold supplement
  linarith only [mul_le_mul_of_nonneg_left hl unitVolume_pos.le]

theorem View.supplement_bound (v : View F c r) (hK : 0 < K) (hR : r ≤ R) :
    supplement (16*K*(32*(1/8)/v.pose.2.val)*R) ≤
      supplement (192*K*F.period) + 4^3 * 3 * unitVolume * log (R/r) := by
  have hr := v.pos
  have ht := hr.trans_le hR
  have hm : 0 < v.scale.val := v.scale.property
  have hp := F.period_pos
  refine le_trans ?_ (increment (by positivity : 0 ≤ 192*K*F.period)
    ((one_le_div hr).mpr hR))
  change supplement (16*K*(32*(1/8)/v.scale.val)*R) ≤ _
  refine supplement_mono (by positivity) ?_
  field_simp
  linarith only [v.lower]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
