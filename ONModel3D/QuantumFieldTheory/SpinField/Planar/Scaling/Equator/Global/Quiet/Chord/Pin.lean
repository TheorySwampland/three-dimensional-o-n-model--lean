module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! A circular piece moves strictly with its signed radius away
from its fixed point of tangency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real

variable {r s u v x y : ℝ}

/-- The circle through the origin with prescribed normal and signed radius. -/
def pin (r u x : ℝ) := lift r (x+r*sin u) - r*cos u

def tangent (r u x : ℝ) := grade r (x+r*sin u)

theorem lift_angle (hr : r ≠ 0) (hu : 0 ≤ cos u) :
    lift r (r*sin u) = r*cos u := by
  rw [lift,mul_div_cancel_left₀ _ hr,show 1 - sin u ^ 2 = cos u ^ 2 by linarith only [sin_sq_add_cos_sq u],sqrt_sq hu]

theorem pin_zero (hr : r ≠ 0) (hu : 0 ≤ cos u) : pin r u 0 = 0 := by
  rw [pin,zero_add,lift_angle hr hu,sub_self]

theorem pin_dist (hr : r ≠ 0)
    (hx : |x+r*sin u| ≤ |r|/128) (hy : |y+r*sin u| ≤ |r|/128) :
    |pin r u y - pin r u x| ≤ 1/32 * |y-x| := by
  rw [pin,pin,sub_sub_sub_cancel_right]
  simpa only [add_sub_add_right_eq_sub] using lift_dist hr hx hy

theorem pin_error (hr : r ≠ 0)
    (hx : |x+r*sin u| ≤ |r|/128) (hy : |y+r*sin u| ≤ |r|/128) :
    |pin r u y - pin r u x - tangent r u x * (y-x)| ≤ 2/|r| * (y-x)^2 := by
  rw [pin,pin,sub_sub_sub_cancel_right,tangent]
  simpa only [add_sub_add_right_eq_sub] using lift_error hr hx hy

theorem relation (hr : r ≠ 0) (hx : |x+r*sin u| ≤ |r|/128) :
    x^2 + (pin r u x)^2 + 2*r*(x*sin u + pin r u x*cos u) = 0 := by
  unfold pin
  linarith only [lift_sq hr hx, congrArg (fun c => r^2*c) (sin_sq_add_cos_sq u)]

theorem pinned (hr : r ≠ 0) (hu : 0 ≤ cos u)
    (hu' : |r*sin u| ≤ |r|/128) (hx : |x+r*sin u| ≤ |r|/128) :
    |pin r u x| ≤ 1/32 * |x| := by
  simpa only [pin_zero hr hu,sub_zero] using
    pin_dist hr (x := 0) (by rwa [zero_add]) hx

theorem strict (hrs : r < s) (hh : 0 < r*s) (hu : 1/2 ≤ cos u)
    (hu₁ : |r*sin u| ≤ |r|/128) (hu₂ : |s*sin u| ≤ |s|/128)
    (hx : |x| ≤ |s|) (hxr : |x+r*sin u| ≤ |r|/128) (hxs : |x+s*sin u| ≤ |s|/128)
    (hne : x ≠ 0) : pin r u x < pin s u x := by
  have hr := left_ne_zero_of_mul hh.ne'
  have hs := right_ne_zero_of_mul hh.ne'
  have hc : 0 ≤ cos u := by linarith only [hu]
  have h₁ := pinned hr hc hu₁ hxr
  have h₂ := pinned hs hc hu₂ hxs
  have hpos : 0 < r*(pin s u x + pin r u x + 2*s*cos u) := by
    rcases (mul_pos_iff.mp hh) with h|h
    · rw [abs_of_pos h.2] at hx
      apply mul_pos h.1
      linarith only [hx,(abs_le.mp h₁).1,(abs_le.mp h₂).1,h.2,
        mul_le_mul_of_nonneg_left hu h.2.le]
    rw [abs_of_neg h.2] at hx
    apply mul_pos_of_neg_of_neg h.1
    linarith only [hx,(abs_le.mp h₁).2,(abs_le.mp h₂).2,h.2,
      mul_le_mul_of_nonpos_left hu h.2.le]
  have hq : (pin s u x-pin r u x)*(r*(pin s u x + pin r u x + 2*s*cos u)) =
      (s-r)*(x^2+pin r u x^2) := by
    linarith only [congrArg (fun y => s*y) (relation hr hxr),
      congrArg (fun y => r*y) (relation hs hxs)]
  have he := mul_pos (sub_pos.mpr hrs) (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero hne) (sq_nonneg (pin r u x)))
  rw [← hq] at he
  exact sub_pos.mp (pos_of_mul_pos_left he hpos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
