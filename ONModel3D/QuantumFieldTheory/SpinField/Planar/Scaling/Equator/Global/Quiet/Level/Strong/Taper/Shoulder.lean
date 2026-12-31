module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Shoulder
import Mathlib.Tactic.Linarith

/-! A local equality on either horizontal shoulder suffices.
In particular, the other shoulder can belong to the opposite
extreme arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Edge (coord band Shoulder)

variable {c : ℂ} {N : Set ℂ} {u : ℝ}

theorem real_re (c z : ℂ) : (coord c 1 z).re = z.re-c.re := by
  simp [coord]

theorem real_im (hc : c.im = 0) (z : ℂ) : (coord c 1 z).im = z.im := by
  simp [coord,hc]

theorem band_frame (he : |e| = 1) (hs : 0 < s) (hz : z ∈ band c 1 s e) :
    dist z c < 24*s := by
  have ha : |(coord c 1 z).re| < 18*s := by
    rw [← one_mul |(coord c 1 z).re|,← he,← abs_mul,
      abs_of_pos (show 0 < e*(coord c 1 z).re by linarith only [hs,hz.1.1])]
    exact hz.1.2
  have hb := Complex.norm_le_abs_re_add_abs_im (coord c 1 z)
  rw [Edge.norm_coord] at hb
  linarith only [hb,hz.2,ha,hs]

namespace Site

variable (h : Site p c s)

include h

theorem shoulder (he : |e| = 1) (hu : |u| = 1) (ht : t ∈ Icc (0:ℝ) (s/100))
    (hn : N ∩ band c 1 s e = ball (pole p u) (span p+t) ∩ band c 1 s e ∨
      N ∩ band c 1 s e = (closedBall (pole p u) (span p+t))ᶜ ∩ band c 1 s e) :
    Nonempty (Shoulder N c 1 s e) := by
  have hh (z) (hz : z ∈ band c 1 s e) := (band_frame he h.pos hz).le
  refine ⟨pole p u,span p+t,h.reach.trans (le_add_of_nonneg_right ht.1),hn,?_,?_⟩
  · have hl (z) (hz : z ∈ band c 1 s e) (hl : s ≤ u*z.im) :=
      (h.inner hu (hh z hz) hl).le.trans (le_add_of_nonneg_right ht.1)
    have hr (z) (hz : z ∈ band c 1 s e) (hr : u*z.im ≤ -s) :=
      (h.outer hu (hh z hz) hr ht).le
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu with rfl|rfl
    · right
      constructor
      · intro z hz hy
        rw [real_im h.real] at hy
        exact hl z hz (by linarith only [h.pos,hy])
      intro z hz hy
      rw [real_im h.real] at hy
      exact hr z hz (by linarith only [h.pos,hy])
    left
    constructor
    · intro z hz hy
      rw [real_im h.real] at hy
      exact hl z hz (by linarith only [h.pos,hy])
    intro z hz hy
    rw [real_im h.real] at hy
    exact hr z hz (by linarith only [h.pos,hy])
  intro z hz hr w hw ht'
  rw [real_im h.real,real_im h.real,real_re,real_re,sub_sub_sub_cancel_right]
  exact h.slope_le_one hu (hh z hz) (hh w hw) (hr.trans ht'.symm)

theorem zero_shift : (0:ℝ) ∈ Icc 0 (s/100) :=
  ⟨le_rfl,div_nonneg h.pos.le (by norm_num)⟩

theorem lower_shoulder (he : |e| = 1)
    (hn : ∀ z ∈ band c 1 s e, z ∈ N ↔ z ∈ Chord.cap p (-12)) :
    Nonempty (Shoulder N c 1 s e) := by
  refine h.shoulder he abs_one h.zero_shift (.inr ?_)
  ext z
  rw [add_zero,mem_inter_iff,mem_inter_iff,mem_compl_iff,mem_closedBall,not_le]
  by_cases hz : z ∈ band c 1 s e
  · rw [hn z hz,lower_mem h.size (h.inside (band_frame he h.pos hz).le)]
  simp [hz]

theorem upper_shoulder (he : |e| = 1)
    (hn : ∀ z ∈ band c 1 s e, z ∈ N ↔ z ∈ Chord.cap p 12) :
    Nonempty (Shoulder N c 1 s e) := by
  refine h.shoulder he (by norm_num : |(-1:ℝ)| = 1) h.zero_shift (.inl ?_)
  ext z
  rw [add_zero,mem_inter_iff,mem_inter_iff,mem_ball]
  by_cases hz : z ∈ band c 1 s e
  · rw [hn z hz,upper_mem h.size (h.inside (band_frame he h.pos hz).le)]
  simp [hz]

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
