module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Direction
import Mathlib.Tactic.Linarith

/-! A point on the outer moving wing that lies between the two
circles has already been read on the preceding part of the arc. -/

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

theorem filled (b : Band θ r d y) (hk : |k| ≤ d)
    (hg : ‖y-(a.frame θ r k).base‖ < 2*w) (hx : w/8 < ‖y-(a.frame θ r k).base‖)
    (hc : 0 < coord (a.frame θ r k) y) :
    t - 10*w < meridianNormal θ y ∧ meridianNormal θ y < t := by
  have hf := h.in_disk s hk hg
  have hi := abs_le.mp (h.alignment s b hf)
  have ht := (abs_le.mp ((a.tangent_error θ r k b.unit).trans hk)).2
  have hb := abs_real_inner_le_norm (a.old θ r).tangent (y-(a.old θ r).base)
  rw [inner_sub_right,Frame.tb,sub_zero,Frame.norm_tangent,one_mul,← coord] at hb
  have hv : |a.v * coord (a.old θ r) y| < 4*w := by
    rw [abs_mul,abs_of_pos a.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) a.v_bound).trans_lt (hb.trans_lt hf)
  refine ⟨by linarith only [hi.1,h.at_site,(abs_lt.mp hv).1,h.inc,h.wide],?_⟩
  by_contra! hm
  have ht' := mul_le_mul_of_nonneg_left
    (show coord (a.old θ r) y ≤ d by linarith only [ht,hc]) a.pos.le
  have he : |meridianNormal θ y - a.u*sin r| ≤ 3*stride q w := abs_le.mpr
    ⟨by linarith only [hm,h.at_site,h.inc],
      by linarith only [hi.2,ht',mul_le_of_le_one_left s.time.le a.v_bound,s.slow_stride,h.inc]⟩
  have hh := h.near s b (h.local_window hf).1 he
  have hr := (a.drift θ r k).trans hk
  rw [norm_sub_rev] at hr
  exact hx.not_ge ((norm_sub_le_norm_sub_add_norm_sub _ (a.old θ r).base _).trans
    (by linarith only [hh,hr,s.slow_width,s.time]))

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
