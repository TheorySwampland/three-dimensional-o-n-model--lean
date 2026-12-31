module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Switch
import Mathlib.Tactic.Linarith

/-! The extra width near the contact and the curvature gap farther
away give uniform margins for both comparison arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

def Guard (f : Frame) (w b a : ℝ) (y : Space) :=
  0 < f.score a y ∧ (w/8 < ‖y-f.base‖ ∨ b < f.score a y)

def Reach (f : Frame) (w b a : ℝ) (y : Space) :=
  0 < f.score a y ∨ (‖y-f.base‖ < w/4 ∧ -b < f.score a y)

variable {q w d L a c b : ℝ} {f : Frame} {y : Space}

theorem rise (hy : ‖y‖ = 1) (ha : a+1 ≤ c) :
    f.score a y + ‖y-f.base‖^2/2 ≤ f.score c y := by
  rw [Frame.score_chord _ _ hy,Frame.score_chord _ _ hy]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖y-f.base‖)]

theorem Guard.rise (h : Guard f w (Frame.width w (L*d)) a y)
    (s : Step q w L d) (hy : ‖y‖ = 1) (ha : a+1 ≤ c) : 11*d < f.score c y := by
  have hi := Middle.rise (f := f) hy ha
  rcases h.2 with hx|hx
  · have hr := pow_le_pow_left₀ (div_nonneg s.wide.le (by norm_num : (0:ℝ) ≤ 8)) hx.le 2
    linarith only [hr,s.slow,s.time,hi,h.1]
  linarith only [hx,s.width,s.time,hi,sq_nonneg ‖y-f.base‖]

theorem Guard.cross (h : Guard f w (Frame.width w (L*d)) a y)
    (s : Step q w L d) (hy : ‖y‖ = 1) (hf : ‖y-f.base‖ ≤ 1/100)
    (ht : |coord f y| ≤ d) (ha : |a| ≤ 10) (hc : |c| ≤ 10) : 11*d < f.score c y := by
  rcases lt_or_ge (‖y-f.base‖^2) (10*d) with hr|hr
  · have hu := h.2.resolve_left (central s hr).not_gt
    linarith only [similar hy hr ha hc,hu,s.width,s.time]
  exact lt_trans (by linarith only [hr,s.time])
    (stronger hy hf ht (by linarith only [s.short_time]) hr ha hc h.1)

theorem Reach.cross (s : Step q w L d) (hy : ‖y‖ = 1) (hf : ‖y-f.base‖ ≤ 1/100)
    (ht : |coord f y| ≤ d) (ha : |a| ≤ 10) (hc : |c| ≤ 10) (h : 0 < f.score a y) :
    Reach f w (Frame.width w (L*d)) c y := by
  rcases lt_or_ge (‖y-f.base‖^2) (10*d) with hr|hr
  · exact .inr ⟨by linarith only [central s hr,s.wide],
      by linarith only [similar hy hr ha hc,h,s.width,s.time]⟩
  exact .inl ((by linarith only [hr,s.time] : 0 ≤ 8*‖y-f.base‖^2).trans_lt
    (stronger hy hf ht (by linarith only [s.short_time]) hr ha hc h))

theorem Reach.lowered (s : Step q w L d) (hy : ‖y‖ = 1)
    (ha : a+1 ≤ c) (hc : |c| ≤ 10) {m : Axis} {θ r k : ℝ} (hk : |k| ≤ d)
    (h : 0 < (m.old θ r).score a y) :
    Reach (m.frame θ r k) w (Frame.width w (L*d)) c y := by
  have he := (abs_le.mp (m.score_error θ r k hy hc)).1
  have hi := rise (f := m.old θ r) hy ha
  by_cases ht : w/8 ≤ ‖y-(m.old θ r).base‖
  · have hr := pow_le_pow_left₀ (div_nonneg s.wide.le (by norm_num : (0:ℝ) ≤ 8)) ht 2
    exact .inl (by linarith only [hr,s.slow,s.time,h,hi,he,hk])
  have hd := (m.drift θ r k).trans hk
  rw [norm_sub_rev] at hd
  exact .inr ⟨(norm_sub_le_norm_sub_add_norm_sub _ (m.old θ r).base _).trans_lt
    (by linarith only [ht,s.slow_width,s.time,hd]),
    by linarith only [s.width,s.time,h,hi,he,hk,sq_nonneg ‖y-(m.old θ r).base‖]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
