module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two active axes are close when the disks are supported
near the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric Biarc
open Latitude (widths)
open Bow.Fan (Chart Data post offset)
open scoped RealInnerProductSpace

theorem axis_inner (d b c : ℝ) :
    ⟪axis d b,axis d c⟫ = cos d^2 + sin d^2*cos (b-c) := by
  rw [axis_dot,Tip.altitude,Tip.east,cos_sub]
  simp only [axis,Tip.seamFrame,Turn.frame,Turn.longitude,Tip.meridianFrame,
    triple_zero,triple_one,triple_two]
  ring

theorem axis_norm (d b : ℝ) : ‖axis d b‖ = 1 :=
  (Tip.seamFrame (show (1:ℝ)^2 = 1 by norm_num) d b).norm_base

theorem axis_distance {θ d r : ℝ} (h : Data θ d r) (b c : ℝ) :
    Fan.scale θ d r*‖axis d b-axis d c‖ =
      dist (post θ d b r) (post θ d c r) := by
  apply (sq_eq_sq₀ (mul_nonneg (show 0 ≤ Fan.scale θ d r by linarith only [h.factor.1]) (norm_nonneg _))
    dist_nonneg).mp
  rw [mul_pow,norm_sub_sq_real,axis_norm,axis_norm,axis_inner,post,post,
    Fan.on_ray,offset]
  linarith only [congrArg (fun t => Fan.scale θ d r^2*t) (sin_sq_add_cos_sq d)]

variable {θ d u β w l b c r : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Pin.axes (h : Pin θ d u β w l g X Y p b) (k : Pin θ d u β w l g X Y p c)
    (hr : r ∈ widths) :
    ‖axis d b-axis d c‖ ≤ 1000000*w := by
  have ht := h.panel.scene.view hr
  have hi := mul_le_mul_of_nonneg_right ht.factor.1 (norm_nonneg (axis d b-axis d c))
  rw [axis_distance ht] at hi
  have hj := dist_triangle_right (post θ d b r) (post θ d c r) (g.center r)
  linarith only [hi,hj,h.center r hr,k.center r hr,h.panel.fits.lower,h.panel.pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
