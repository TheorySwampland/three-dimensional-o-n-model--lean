module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Perpendicular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sweep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Endpoint disks and the middle disk cross along the two
angular bisectors. Both directions on each bisector are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real

def notch (θ d b t : ℝ) (k : ℝ → ℝ) : Chart where
  center := post θ d b
  radius := size θ d
  start r := k r • unit (b-t)
  finish r := k r • unit (b+t)

theorem right_gap (θ d r b t : ℝ) (x : ℂ) :
    score θ d r x b - score θ d r x (b+2*t) =
      4*offset θ d r*sin t*(sin t*along x b - cos t*across x b) := by
  have he : cos (2*t) = 1 - 2*sin t^2 := by
    rw [cos_two_mul]
    linarith only [sin_sq_add_cos_sq t]
  simp only [score_eq,along,across,sin_add,cos_add,sin_two_mul,he]
  ring

theorem left_gap (θ d r b t : ℝ) (x : ℂ) :
    score θ d r x b - score θ d r x (b-2*t) =
      4*offset θ d r*sin t*(sin t*along x b + cos t*across x b) := by
  have he : cos (2*t) = 1 - 2*sin t^2 := by
    rw [cos_two_mul]
    linarith only [sin_sq_add_cos_sq t]
  simp only [score_eq,along,across,sin_sub,cos_sub,sin_two_mul,he]
  ring

variable {θ d r b t : ℝ} {k : ℝ → ℝ}

theorem start_along (θ d r b t : ℝ) (k : ℝ → ℝ) :
    along ((notch θ d b t k).start r) b = k r*cos t := by
  dsimp only [notch]
  rw [along_ray,show b-t-b = -t by ring,cos_neg]

theorem start_across (θ d r b t : ℝ) (k : ℝ → ℝ) :
    across ((notch θ d b t k).start r) b = -(k r*sin t) := by
  dsimp only [notch]
  rw [across_ray,show b-t-b = -t by ring,sin_neg,mul_neg]

theorem finish_along (θ d r b t : ℝ) (k : ℝ → ℝ) :
    along ((notch θ d b t k).finish r) b = k r*cos t := by
  dsimp only [notch]
  rw [along_ray,add_sub_cancel_left]

theorem finish_across (θ d r b t : ℝ) (k : ℝ → ℝ) :
    across ((notch θ d b t k).finish r) b = k r*sin t := by
  dsimp only [notch]
  rw [across_ray,add_sub_cancel_left]

theorem start_eq (θ d r b t : ℝ) (k : ℝ → ℝ) :
    score θ d r ((notch θ d b t k).start r) b =
    score θ d r ((notch θ d b t k).start r) (b-2*t) := by
  apply sub_eq_zero.mp
  rw [left_gap,start_along,start_across]
  ring

theorem finish_eq (θ d r b t : ℝ) (k : ℝ → ℝ) :
    score θ d r ((notch θ d b t k).finish r) b =
    score θ d r ((notch θ d b t k).finish r) (b+2*t) := by
  apply sub_eq_zero.mp
  rw [right_gap,finish_along,finish_across]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
