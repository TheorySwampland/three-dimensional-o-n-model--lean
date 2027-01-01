module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sign test on a reference circumference is equivalent
to strict precedence of the middle disk over both of the outer
disks, with reversed precedence on the second bisector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real

variable {θ d b t r : ℝ} {k : ℝ → ℝ} {x : ℂ}

namespace Crossing

def meridian (θ d r b : ℝ) (x : ℂ) := foot (post θ d b r) (size θ d r) x

theorem polarity (hk : Crossing θ d t k) (h : Data θ d r) (ht : t ∈ Ioc 0 (π/2))
    (x : ℂ) (b : ℝ) :
    x ∈ side (post θ d b r) ((notch θ d b t k).start r) ((notch θ d b t k).finish r) ↔
      0 < (along (meridian θ d r b x) b - k r*cos t)*k r := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have hp : 0 < size θ d r := by linarith only [h.range.1]
  rw [arc_test (hk.start h b) (hk.finish h b) hp,perpendicular _ _ b,along_sub,along_sub,
    across_sub _ ((notch θ d b t k).start r) b,finish_along,start_along,sub_self,mul_zero]
  rw [across_sub,finish_across,start_across,zero_sub,neg_lt_zero,meridian]
  rw [show k r*sin t - -(k r*sin t) = k r * (2*sin t) by ring,← mul_assoc,
    mul_pos_iff_of_pos_right (mul_pos two_pos hs)]

theorem relation (hk : Crossing θ d t k) (h : Data θ d r) (he : x ≠ post θ d b r) :
    let y := meridian θ d r b x
    along y b ^ 2 + across y b ^ 2 - k r^2 =
      2*offset θ d r*(along y b - k r*cos t) := by
  let y := meridian θ d r b x
  have hv : score θ d r y b = 0 := by
    rw [score,power,show y = foot (post θ d b r) (size θ d r) x from rfl,
      foot_norm he (by linarith only [h.range.1]),sub_self]
  rw [score_eq] at hv
  dsimp only
  rw [across_sq]
  linarith only [hv,hk.eq r h.radius]

theorem plus_test (hk : Crossing θ d t k) (h : Data θ d r) (ht : t ∈ Ioc 0 (π/2))
    (hpos : 0 < k r) (he : x ≠ post θ d b r) :
    let g := notch θ d b t k
    let y := meridian θ d r b x
    x ∈ side (g.center r) (g.start r) (g.finish r) ↔
      score θ d r y (b-2*t) < 0 ∧ score θ d r y (b+2*t) < 0 := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,pi_pos],ht.2⟩)
  let y := meridian θ d r b x
  have hv : score θ d r y b = 0 := by
    rw [score,power,show y = foot (post θ d b r) (size θ d r) x from rfl,
      foot_norm he (by linarith only [h.range.1]),sub_self]
  have hl : 2*|offset θ d r| < k r := by
    have hh := hk.bound _ h.radius
    rw [abs_of_pos hpos] at hh
    rw [abs_of_pos h.offset_bounds.1]
    linarith only [hh,h.offset_bounds.2]
  have ha : 0 < 4*offset θ d r*sin t := mul_pos (mul_pos (by norm_num) h.offset_bounds.1) hs
  dsimp only
  rw [show (notch θ d b t k).center r = post θ d b r from rfl,hk.polarity h ht,mul_pos_iff_of_pos_right hpos,sub_pos,
    ← wedge ht hl (hk.relation h he),band_test hc]
  have hl' : score θ d r y (b-2*t) < 0 ↔
      0 < sin t*along y b + cos t*across y b := by
    have hd := left_gap θ d r b t y
    rw [hv] at hd
    rw [← sub_pos,hd,mul_pos_iff_of_pos_left ha]
  have hr' : score θ d r y (b+2*t) < 0 ↔
      0 < sin t*along y b - cos t*across y b := by
    have hd := right_gap θ d r b t y
    rw [hv] at hd
    rw [← sub_pos,hd,mul_pos_iff_of_pos_left ha]
  rw [hl',hr',and_comm]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
