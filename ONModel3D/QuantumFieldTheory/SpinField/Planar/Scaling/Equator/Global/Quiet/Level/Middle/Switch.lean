module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Near the meridian where the active arc changes, every positive
score has a margin proportional to the squared radius, except in a
central disk whose squared radius is comparable to the time step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

variable {q w L d : ℝ} {f : Frame} {y : Space} {a c : ℝ}

theorem switched (hy : ‖y‖ = 1) (hf : ‖y-f.base‖ ≤ 1/100) (ht : |coord f y| ≤ d)
    (hd : d ≤ 1) (hr : 10*d ≤ ‖y-f.base‖^2) :
    30*(‖y-f.base‖^2/2) ≤ |⟪f.normal,y⟫| := by
  have hm := f.coordinates y
  rw [real_inner_self_eq_norm_sq,hy,← coord] at hm
  have hp := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hp
  obtain ⟨h₁,h₂⟩ := chord_bound f.norm_base hy hf
  rw [← chord f.norm_base hy,← sq_le_sq₀ (mul_nonneg (by norm_num) h₁) (abs_nonneg _),sq_abs]
  linarith only [hp,hm,h₁,mul_le_mul_of_nonneg_left h₂ h₁,chord f.norm_base hy,
    hr,mul_le_of_le_one_right ((abs_nonneg _).trans ht) hd]

theorem stronger (hy : ‖y‖ = 1) (hf : ‖y-f.base‖ ≤ 1/100) (ht : |coord f y| ≤ d)
    (hd : d ≤ 1) (hr : 10*d ≤ ‖y-f.base‖^2) (ha : |a| ≤ 10) (hc : |c| ≤ 10)
    (h : 0 < f.score a y) : 8*‖y-f.base‖^2 < f.score c y := by
  have hi := switched hy hf ht hd hr
  have hr' := sq_nonneg ‖y-f.base‖
  have ha' := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hr'
  have hc' := mul_le_mul_of_nonneg_right (abs_le.mp hc).1 hr'
  rw [Frame.score_chord _ _ hy] at h ⊢
  rcases le_total 0 ⟪f.normal,y⟫ with hn|hn
  · rw [abs_of_nonneg hn] at hi
    linarith only [hi,ha',h,hr']
  rw [abs_of_nonpos hn] at hi
  linarith only [hi,h,ha',hc',hr']

theorem central (s : Step q w L d) (hr : ‖y-f.base‖^2 < 10*d) :
    ‖y-f.base‖ < w/8 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (div_nonneg s.wide.le (by norm_num))]
  linarith only [hr,s.slow,s.time]

theorem similar (hy : ‖y‖ = 1) (hr : ‖y-f.base‖^2 < 10*d)
    (ha : |a| ≤ 10) (hc : |c| ≤ 10) :
    f.score a y - 100*d < f.score c y := by
  rw [Frame.score_chord _ _ hy,Frame.score_chord _ _ hy]
  linarith only [hr,mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg ‖y-f.base‖),
    mul_le_mul_of_nonneg_right (abs_le.mp hc).1 (sq_nonneg ‖y-f.base‖)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
