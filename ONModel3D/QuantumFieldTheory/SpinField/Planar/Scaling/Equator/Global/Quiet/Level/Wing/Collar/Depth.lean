module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Gate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the reciprocal coordinate to measure depth near a circular
cut. Shifting the depth now translates the curvature parameter by
the same amount on both arms. Only the exterior of a smaller disk
is used, so a real Lipschitz extension suffices at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Metric Real Set Biarc
open Strong.Opening (lip_shift lip_abs)
open scoped RealInnerProductSpace

def radius (z : ℂ) := ‖stereo z-north‖
def inverse (w a : ℝ) (z : ℂ) := w^2/1024*(a-2*(z⁻¹).re)
def away (w : ℝ) := {z : ℂ | w/4 ≤ ‖z‖}
def shift (w s : ℝ) := 1024*s/w^2

variable {w a s : ℝ} {z y : ℂ} {f : Frame}

theorem radius_le (z : ℂ) : radius z ≤ ‖z‖ := by
  have hh := Strong.Chord.contract z 0
  rw [sub_zero,← Pivot.axis_base 0] at hh
  exact hh

theorem radius_sq (z : ℂ) : (radius z)^2 = 4*‖z‖^2/(4+‖z‖^2) :=
  Strong.Hinge.axial_chord (Pivot.axis 0) z

theorem radius_lip : LipschitzWith 1 radius := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun z y => ?_
  rw [Real.dist_eq,dist_eq_norm]
  simpa only [NNReal.coe_one,one_mul,radius,sub_sub_sub_cancel_right] using
    (abs_norm_sub_norm_le (stereo z-north) (stereo y-north)).trans
      (by rw [sub_sub_sub_cancel_right]; exact Strong.Chord.contract z y)

theorem coord_lip (f : Frame) : LipschitzWith 1 (fun z => coord f (stereo z)) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun z y => ?_
  rw [Real.dist_eq,coord,coord,← inner_sub_right,dist_eq_norm]
  have hi := abs_real_inner_le_norm f.tangent (stereo z-stereo y)
  rw [f.norm_tangent,one_mul] at hi
  simpa only [NNReal.coe_one,one_mul] using hi.trans (Strong.Chord.contract z y)

theorem inverse_lip (hw : 0 < w) (a : ℝ) : LipschitzOnWith 1 (inverse w a) (away w) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun z hz y hy => ?_
  change w/4 ≤ ‖z‖ at hz
  change w/4 ≤ ‖y‖ at hy
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hq : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy
  rw [Real.dist_eq,inverse,inverse,← mul_sub,sub_sub_sub_cancel_left,← mul_sub,
    ← Complex.sub_re,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < w^2/1024),
    abs_of_pos (by norm_num : (0:ℝ) < 2),NNReal.coe_one,one_mul,dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two) (by positivity)).trans ?_
  rw [inv_sub_inv (norm_pos_iff.mp hq) (norm_pos_iff.mp hp),norm_div,norm_mul]
  have hh : w^2 ≤ 1024/2 * (‖y‖*‖z‖) := by
    linarith only [mul_le_mul hy hz (by positivity) hq.le,sq_nonneg w]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (z-y))]

def depth (w a : ℝ) : ℂ → ℝ :=
  if h : 0 < w then ((inverse_lip h a).extend_real).choose else fun _ => 0

theorem depth_lip (hw : 0 < w) (a : ℝ) : LipschitzWith 1 (depth w a) := by
  rw [depth,dite_eq_left hw]
  exact ((inverse_lip hw a).extend_real).choose_spec.1

theorem depth_eq (hw : 0 < w) (hz : w/4 ≤ radius z) (a : ℝ) :
    depth w a z = inverse w a z := by
  rw [depth,dite_eq_left hw]
  exact (((inverse_lip hw a).extend_real).choose_spec.2 (hz.trans (radius_le z))).symm

theorem exact_score (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hw : 0 < w) (hz : w/4 ≤ radius z) (a s : ℝ) :
    f.score (a-shift w s) (stereo z) =
      (radius z)^2/2*(1024/w^2)*(depth w a z-s) := by
  have hp : 0 < ‖z‖ := (show 0 < w/4 by positivity).trans_le (hz.trans (radius_le z))
  have hi : ⟪f.normal,stereo z⟫ = 4*z.re/(4+‖z‖^2) := by
    rw [hg,stereo_inner,triple_zero,triple_one,triple_two]
    ring
  rw [f.score_chord _ (stereo_unit z),hf,hi,depth_eq hw hz,← show radius z = ‖stereo z-north‖ from rfl,
    radius_sq,inverse,shift,Complex.inv_re,Complex.normSq_eq_norm_sq]
  field_simp
  ring

theorem depth_iff (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hw : 0 < w) (hz : w/4 ≤ radius z) (a s : ℝ) :
    s < depth w a z ↔ 0 < f.score (a-shift w s) (stereo z) := by
  have hp : 0 < radius z := (show 0 < w/4 by positivity).trans_le hz
  rw [exact_score hf hg hw hz,mul_pos_iff_of_pos_left (by positivity),sub_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
