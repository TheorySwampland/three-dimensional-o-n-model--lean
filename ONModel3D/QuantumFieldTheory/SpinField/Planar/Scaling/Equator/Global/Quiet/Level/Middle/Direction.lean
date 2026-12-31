module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The meridian coordinate agrees with the tangent coordinate to
second order, with positive slope throughout the chosen window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

namespace Location

variable {a : Axis} {θ r q w t d L k : ℝ} {y : Space}
    (h : Location a θ r q w t) (s : Step q w L d)
include h s

theorem radial_error (b : Band θ r d y) (hf : ‖y-(a.old θ r).base‖ < 4*w) :
    |a.radial θ y - sin r| ≤ 100*w^2 := by
  have he := chord (a.old θ r).norm_base b.unit
  rw [Axis.axis_dot] at he
  have hp := pow_le_pow_left₀ (norm_nonneg _) hf.le 2
  have hc := (radius_bounds h.radius).2.2
  have hu := mul_le_mul_of_nonneg_left
    (show cos r-altitude θ 0 y ≤ d by linarith only [b.high]) (by linarith only [hc] : 0 ≤ cos r)
  have hl := mul_nonneg (by linarith only [hc] : 0 ≤ cos r) (sub_nonneg.mpr b.low)
  apply le_of_mul_le_mul_left _ h.sin_pos
  conv_lhs => rw [← abs_of_pos h.sin_pos,← abs_mul,abs_of_pos h.sin_pos]
  have hi := mul_le_mul_of_nonneg_right (radius_bounds h.radius).1 (sq_nonneg w)
  exact abs_le.mpr ⟨by linarith only [he,hp,hl,hi,sin_sq_add_cos_sq r,sq_nonneg w],
    by linarith only [he,hu,hi,sin_sq_add_cos_sq r,s.slow,sq_nonneg ‖y-(a.old θ r).base‖,
      mul_le_of_le_one_left s.time.le (cos_le_one r),sq_nonneg w]⟩

theorem alignment (b : Band θ r d y) (hf : ‖y-(a.old θ r).base‖ < 4*w) :
    |meridianNormal θ y - a.u*sin r - a.v*coord (a.old θ r) y| ≤ stride q w/100 := by
  rw [a.split θ r y,show a.u*a.radial θ y + a.v*coord (a.old θ r) y -
      a.u*sin r-a.v*coord (a.old θ r) y = a.u*(a.radial θ y-sin r) by ring,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a.u_bound).trans
    ((h.radial_error s b hf).trans (by linarith only [h.room,sq_nonneg w]))

theorem ahead (b : Band θ r d y) (hf : ‖y-(a.old θ r).base‖ < 4*w)
    (hm : meridianNormal θ y ≤ t+stride q w) :
    coord (a.old θ r) y < -(stride q w/2) := by
  have he := (abs_le.mp (h.alignment s b hf)).1
  by_contra! hc
  linarith only [he,h.at_site,hm,h.inc,mul_le_mul_of_nonneg_left hc a.pos.le,
    mul_le_of_le_one_left h.inc.le a.v_bound]

theorem in_disk (hk : |k| ≤ d) (hy : ‖y-(a.frame θ r k).base‖ < 2*w) :
    ‖y-(a.old θ r).base‖ < 4*w :=
  (norm_sub_le_norm_sub_add_norm_sub _ (a.frame θ r k).base _).trans_lt
    (by linarith only [hy,(a.drift θ r k).trans hk,s.slow_width,h.wide])

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
