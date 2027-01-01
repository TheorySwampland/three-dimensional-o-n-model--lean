module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A thin meridian strip and a short transverse interval localize the change to two tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

structure Shade (d s r w : ℝ) (x : Space) : Prop where
  height : |altitude d s x - cos r| ≤ 10*w^2
  side : |northward s x| ≤ 4*w

theorem Shade.near (h : Shade d s r w x) (hx : ‖x‖ = 1) (hw : 0 < w)
    (hr : r ∈ widths) (hj : j^2 = 1) (ht : 0 ≤ j * turn d s x) :
    ‖x-axis (d+j*r) s‖ ≤ 10*w := by
  have hu := lengths d s hx
  have hs := (Tip.radius_bounds hr).1
  have hv : |altitude d s x| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [hu,sq_nonneg (northward s x),sq_nonneg (turn d s x)]
  have hc : cos r^2 - cos r*altitude d s x ≤ 10*w^2 := by
    have ha := mul_le_mul (abs_cos_le_one r) h.height (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at ha
    linarith only [(abs_le.mp ha).1]
  have ha := mul_le_mul h.height (show |altitude d s x+cos r| ≤ 2 from
    (abs_add_le ..).trans (by linarith only [hv,abs_cos_le_one r])) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha
  have hn := pow_le_pow_left₀ (abs_nonneg _) h.side 2
  rw [sq_abs] at hn
  have hb : sin r^2 - sin r*(j * turn d s x) ≤ 36*w^2 := by
    rcases le_total (j*turn d s x) (sin r) with hi|hi
    · have he : (j*turn d s x)^2 = turn d s x^2 := by rw [mul_pow,hj,one_mul]
      linarith only [hu,sin_sq_add_cos_sq r,hn,(abs_le.mp ha).2,he,
        mul_le_mul_of_nonneg_right hi ht]
    linarith only [mul_le_mul_of_nonneg_left hi (by linarith only [hs] : 0 ≤ sin r),sq_nonneg w]
  have hh := chord (axis_norm (d+j*r) s) hx
  rw [axis_dot,rotate,Tip.signed_sin hj,Tip.signed_cos hj] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [hc,hb,hh,sin_sq_add_cos_sq r,sq_nonneg w]

theorem Shade.located (h : Shade d s r w x) (hx : ‖x‖ = 1) (hw : 0 < w)
    (hr : r ∈ widths) :
    ‖x-axis (d+r) s‖ ≤ 10*w ∨ ‖x-axis (d-r) s‖ ≤ 10*w := by
  rcases le_total 0 (turn d s x) with hi|hi
  · left
    simpa using h.near hx hw hr (show (1:ℝ)^2 = 1 by norm_num) (by simpa using hi)
  right
  simpa [sub_eq_add_neg] using
    h.near hx hw hr (show (-1:ℝ)^2 = 1 by norm_num) (by simpa using hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
