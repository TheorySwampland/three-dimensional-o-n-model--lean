module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the opposite crossing the smaller cap intersection
supplies the first wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real

variable {θ d b t r : ℝ} {k : ℝ → ℝ} {x : ℂ}

namespace Crossing

theorem minus_test (hk : Crossing θ d t k) (h : Data θ d r) (ht : t ∈ Ioc 0 (π/2))
    (hneg : k r < 0) (he : x ≠ post θ d b r) :
    let g := notch θ d b t k
    let y := meridian θ d r b x
    x ∈ side (g.center r) (g.start r) (g.finish r) ↔
      0 < score θ d r y (b-2*t) ∧ 0 < score θ d r y (b+2*t) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,pi_pos],ht.2⟩)
  let y := meridian θ d r b x
  have hv : score θ d r y b = 0 := by
    rw [score,power,show y = foot (post θ d b r) (size θ d r) x from rfl,
      foot_norm he (by linarith only [h.range.1]),sub_self]
  have hl : 2*|-offset θ d r| < -k r := by
    have hh := hk.bound _ h.radius
    rw [abs_of_neg hneg] at hh
    rw [abs_neg,abs_of_pos h.offset_bounds.1]
    linarith only [hh,h.offset_bounds.2]

  have ha : 0 < 4*offset θ d r*sin t := mul_pos (mul_pos (by norm_num) h.offset_bounds.1) hs
  have he' : (-along y b)^2 + across y b^2 - (-k r)^2 =
      2*(-offset θ d r)*(-along y b - (-k r)*cos t) := by
    linarith only [hk.relation h he]
  have hl' : 0 < score θ d r y (b-2*t) ↔
      0 < sin t*(-along y b) - cos t*across y b := by
    have hd := left_gap θ d r b t y
    rw [hv] at hd
    conv_rhs => rw [← mul_pos_iff_of_pos_left ha]
    constructor <;> intro hg <;> linarith only [hd,hg]
  have hr' : 0 < score θ d r y (b+2*t) ↔
      0 < sin t*(-along y b) + cos t*across y b := by
    have hd := right_gap θ d r b t y
    rw [hv] at hd
    conv_rhs => rw [← mul_pos_iff_of_pos_left ha]
    constructor <;> intro hg <;> linarith only [hd,hg]
  dsimp only
  rw [show (notch θ d b t k).center r = post θ d b r from rfl,hk.polarity h ht,hl',hr',← band_test hc,wedge ht hl he',neg_mul,neg_lt_neg_iff]
  exact ⟨fun hv => sub_neg.mp (neg_of_mul_pos_left hv hneg.le),fun hv =>
    mul_pos_of_neg_of_neg (sub_neg.mpr hv) hneg⟩

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
