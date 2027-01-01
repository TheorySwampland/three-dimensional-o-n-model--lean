module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotate the two meridian coordinates into the latitude basis and locate the two limiting tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

theorem axis_norm (d s : ℝ) : ‖axis d s‖ = 1 :=
  (Tip.seamFrame (show (1:ℝ)^2 = 1 by norm_num) d s).norm_base

def turn (d s : ℝ) (x : Space) := cos d * east s x - sin d * x 0

theorem rotate (d s t : ℝ) (x : Space) :
    altitude (d+t) s x = cos t * altitude d s x + sin t * turn d s x := by
  rw [altitude,altitude,turn,cos_add,sin_add]
  ring

theorem lengths (d s : ℝ) (hx : ‖x‖ = 1) :
    altitude d s x ^ 2 + turn d s x ^ 2 + northward s x ^ 2 = 1 := by
  rw [altitude,turn]
  linear_combination Tip.east_unit s x hx + (x 0^2 + east s x ^2) * sin_sq_add_cos_sq d

theorem step (d s t : ℝ) : altitude d s (axis t s) = cos (d-t) := by
  rw [altitude,east,cos_sub]
  simp only [axis,Tip.seamFrame,Turn.frame,Turn.longitude,Tip.meridianFrame,
    triple_zero,triple_one,triple_two]
  linear_combination sin d * sin t * sin_sq_add_cos_sq s

theorem chord_le (s : ℝ) (a b : ℝ) : ‖axis a s - axis b s‖ ≤ |a-b| := by
  have h := chord (axis_norm b s) (axis_norm a s)
  rw [axis_dot,step,← cos_neg (b-a),neg_sub] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs]
  linarith only [h,one_sub_sq_div_two_le_cos (x := a-b)]

theorem separate (hr : r ∈ widths) (d s : ℝ) :
    4/5 ≤ ‖axis (d+r) s - axis (d-r) s‖ := by
  have h := chord (axis_norm (d-r) s) (axis_norm (d+r) s)
  rw [axis_dot,step,show d-r-(d+r) = -(2*r) by ring,cos_neg,cos_two_mul] at h
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 4/5) (norm_nonneg _)]
  linarith only [h,sin_sq_add_cos_sq r,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) (Tip.radius_bounds hr).1 2]

theorem polar (d s t u : ℝ) :
    altitude d (s+u) (axis t s) = cos d*cos t + sin d*sin t*cos u := by
  rw [altitude,Tip.east_add,east,northward]
  simp only [axis,Tip.seamFrame,Turn.frame,Turn.longitude,Tip.meridianFrame,
    triple_zero,triple_one,triple_two]
  linear_combination sin d * sin t * cos u * sin_sq_add_cos_sq s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
