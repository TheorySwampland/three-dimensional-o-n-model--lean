module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Band
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the portion below the horizontal cutoff, meridian position
and height control the distance to the artificial contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

namespace Axis

variable (a : Axis) (θ r : ℝ) {y : Space}

theorem distance (hy : ‖y‖ = 1) :
    ‖y-(a.old θ r).base‖^2 =
      (altitude θ 0 y - cos r)^2 + (meridianNormal θ y - a.u*sin r)^2 + (y 2+a.v*sin r)^2 := by
  have he := chord (a.old θ r).norm_base hy
  rw [a.axis_dot,radial] at he
  linear_combination -2*he - meridian_unit hy θ - sin_sq_add_cos_sq r - sin r^2*a.unit

theorem transverse (hy : ‖y‖ = 1) :
    (-y 2-a.v*sin r)*(-y 2+a.v*sin r) =
      cos r^2 - altitude θ 0 y ^ 2 +
      (a.u*sin r-meridianNormal θ y)*(a.u*sin r+meridianNormal θ y) := by
  linear_combination meridian_unit hy θ - sin_sq_add_cos_sq r - sin r^2*a.unit

end Axis

namespace Location

variable {a : Axis} {θ r q w t d L : ℝ} {y : Space}
    (h : Location a θ r q w t) (s : Step q w L d)
include h s

theorem below (b : Band θ r d y) (hy : q/4 < -y 2)
    (hm : |meridianNormal θ y - a.u*sin r| ≤ 3*stride q w) :
    |y 2+a.v*sin r| ≤ w/1000 := by
  have hb : |a.u*sin r| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a.u_bound).trans (abs_sin_le_one _)
  have he := abs_add_le (a.u*sin r) (meridianNormal θ y)
  have hp : |a.u*sin r+meridianNormal θ y| ≤ 2 := by linarith only [he,hb,b.meridian_bound]
  have hu := abs_add_le (cos r^2 - altitude θ 0 y ^ 2)
    ((a.u*sin r-meridianNormal θ y)*(a.u*sin r+meridianNormal θ y))
  rw [← a.transverse θ r b.unit,abs_mul,abs_of_nonneg b.altitude_error.1,abs_mul,
    abs_sub_comm (a.u*sin r),abs_of_pos (show 0 < -y 2+a.v*sin r by
      linarith only [hy,h.depth,h.positive])] at hu
  have hk : |-y 2-a.v*sin r| = |y 2+a.v*sin r| := by rw [← neg_add',abs_neg]
  rw [hk] at hu
  have hf := mul_le_mul hm hp (abs_nonneg _) (by have := h.inc; positivity)
  have hs : q/3 ≤ -y 2+a.v*sin r := by linarith only [hy,h.depth,h.positive]
  by_contra! hn
  have hi := mul_lt_mul_of_pos_right hn (by linarith only [hs,h.positive] :
    0 < -y 2+a.v*sin r)
  have hr := mul_le_mul_of_nonneg_left hs (div_nonneg h.wide.le (by norm_num : (0:ℝ) ≤ 1000))
  have hq : 10^5*stride q w = q*w := by unfold stride; ring
  linarith only [hi,hr,hu,hf,s.slow_stride,b.altitude_error.2,hq,h.inc]

theorem near (b : Band θ r d y) (hy : q/4 < -y 2)
    (hm : |meridianNormal θ y - a.u*sin r| ≤ 3*stride q w) :
    ‖y-(a.old θ r).base‖ < w/100 := by
  have hc : |altitude θ 0 y - cos r| ≤ w/1000 := by
    rw [abs_of_nonpos (sub_nonpos.mpr b.low)]
    linarith only [b.high,s.slow_width,s.time]
  have hu : |meridianNormal θ y - a.u*sin r| ≤ w/1000 := by
    linarith only [hm,h.short,h.wide]
  have hs := h.below s b hy hm
  have hh {z : ℝ} (hz : |z| ≤ w/1000) : z^2 ≤ (w/1000)^2 :=
    (sq_abs z).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 2)
  rw [← sq_lt_sq₀ (norm_nonneg _) (div_nonneg h.wide.le (by norm_num)),a.distance θ r b.unit]
  linarith only [hh hc,hh hu,hh hs,sq_pos_of_pos h.wide]

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
