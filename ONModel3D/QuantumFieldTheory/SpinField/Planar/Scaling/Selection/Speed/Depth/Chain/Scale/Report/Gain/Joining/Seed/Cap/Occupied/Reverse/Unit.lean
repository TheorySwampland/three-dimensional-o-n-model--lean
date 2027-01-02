module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The unit transported through reflection agrees with the unit transported into the opposite hemisphere. The reference scale of the cap cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open Stress.Geometry (radius_pos)
open Atlas (change north north_norm openDomain)

variable {κ : Type} {F : Frame κ} {x c : Point 2} {r : ℝ}

def dilation (c : Point 2) (r : ℝ) (x : Point 2) := r^2/QFTInfra.Foundation.radius (x-c)^2

theorem dilation_pos (hr : 0 < r) (hx : x ≠ c) : 0 < dilation c r x :=
  div_pos (pow_pos hr _) (pow_pos (radius_pos (sub_ne_zero.mpr hx)) _)

variable (v : Lens.View F c r)

theorem axis_scale (ha : x ≠ v.pole) :
    (Mixed.scale north v.axis x).val = (4+QFTInfra.Foundation.radius v.pole^2) / QFTInfra.Foundation.radius (x-v.pole)^2 := by
  have hd : x ∈ openDomain v.axis north := by
    intro he
    rw [← Atlas.pole_chart v.norm_axis v.axis_ne,v.axis_pole] at he
    exact ha (Atlas.chart_inj _ he)
  have he : change north v.axis x = change v.axis north x := by
    funext i
    simp only [change,Atlas.coord,Atlas.chart,Atlas.swing_self]
  change Atlas.unit x / Atlas.unit (change north v.axis x) = _
  rw [he]
  change Atlas.quotient v.axis x = _
  rw [← Atlas.quotient_eq v.norm_axis v.axis_ne hd,v.axis_factor,v.axis_pole,
    Atlas.factorAt,div_eq_mul_inv]

theorem normalized_square (hx : x ≠ c) (ha : x ≠ v.pole) :
    QFTInfra.Foundation.radius (v.normalize x)^2 = (2/r)^2 *
      (QFTInfra.Foundation.radius (x-c)^2 * QFTInfra.Foundation.radius (reflected c r x-v.pole)^2 / QFTInfra.Foundation.radius (x-v.pole)^2) := by
  have hh : x-c ≠ v.pole-c := fun h => ha (sub_left_inj.mp h)
  rw [normalize v ha,image_square v.pos (sub_ne_zero.mpr hx) hh,
    sub_sub_sub_cancel_right,reflected,show turn r (x-c)-(v.pole-c) =
      turn r (x-c)+c-v.pole by abel]

theorem transport (hx : x ≠ c) (ha : x ≠ v.pole) (hb : reflected c r x ≠ v.pole) :
    v.scale.val * (Mixed.scale north v.axis (reflected c r x)).val * dilation c r x =
      (Mixed.scale (-north) north (v.normalize x)).val *
        (v.scale.val * (Mixed.scale north v.axis x).val) := by
  have hr := v.pos
  have hp := radius_pos (sub_ne_zero.mpr hx)
  have hd := radius_pos (sub_ne_zero.mpr ha)
  have hy := radius_pos (sub_ne_zero.mpr hb)
  rw [switch_scale (normalize_ne v hx ha hb),normalized_square v hx ha,
    axis_scale v ha,axis_scale v hb,dilation]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
