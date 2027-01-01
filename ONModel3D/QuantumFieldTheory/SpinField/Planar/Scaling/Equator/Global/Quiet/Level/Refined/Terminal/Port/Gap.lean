module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separated angle endpoints stay apart on the cubic grid scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

open Bow.Fan (unit on_ray)

theorem cube (hw : w ∈ tiny) : w^3 ≤ w^2/200 := by
  linarith only [mul_le_mul_of_nonneg_left (show w ≤ 1/200 from hw.2.trans (by norm_num))
    (sq_nonneg w)]

theorem gap (hw : w ∈ tiny) (ha : w/100 ≤ a) (s : ℝ) :
    w^3 ≤ dist (a • unit s) (a • unit (s+w)) := by
  have hp : 0 < a := by linarith only [ha,hw.1]
  have hh : w/2 ∈ tiny := ⟨half_pos hw.1,(half_le_self hw.1.le).trans hw.2⟩
  have he := mul_le_mul ha (trig hh).1 (by linarith only [hw.1]) hp.le
  have hk : w^3 ≤ 2*a*sin (w/2) := by linarith only [cube hw,he]
  rw [← sq_le_sq₀ (pow_nonneg hw.1.le _) dist_nonneg,on_ray,
    show s-(s+w) = -(2*(w/2)) by ring,cos_neg,cos_two_mul]
  linarith only [pow_le_pow_left₀ (pow_nonneg hw.1.le 3) hk 2,
    congrArg (fun t => a^2*t) (sin_sq_add_cos_sq (w/2))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
