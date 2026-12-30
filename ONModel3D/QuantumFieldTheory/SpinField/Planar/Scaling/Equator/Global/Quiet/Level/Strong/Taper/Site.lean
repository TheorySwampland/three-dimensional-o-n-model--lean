module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Disc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real center near a common endpoint. Both extreme arcs and
small shifts of them have controlled height and slope across the
entire frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


variable {c w : ℂ}

structure Site (p : ℝ) (c : ℂ) (s : ℝ) : Prop where
  size : p ∈ Chord.small
  real : c.im = 0
  center : ‖c‖ ≤ p
  close : p-‖c‖ ≤ 1000000*s
  pos : 0 < s
  short : 100*s ≤ p

namespace Site

variable (h : Site p c s)

include h

theorem frame (hz : dist z c ≤ 24*s) : ‖z‖ ≤ 2*p := by
  have hf := dist_triangle z c 0
  rw [dist_zero_right,dist_zero_right] at hf
  linarith only [hf,h.center,h.short,h.pos,hz]

theorem inside (hz : dist z c ≤ 24*s) : z ∈ domain p :=
  mem_ball_zero_iff.mpr ((h.frame hz).trans_lt (by linarith only [h.size.1]))

theorem reach : s ≤ span p := by
  linarith only [h.short,h.size.2,(height_mem h.size).1,height_span p]

theorem variation (hz : dist z c ≤ 24*s) : |‖z‖^2-p^2| ≤ s/1000 := by
  have hd := abs_norm_sub_norm_le z c
  rw [← dist_eq_norm] at hd
  have ht := abs_le.mp (hd.trans hz)
  have ha : |‖z‖-p| ≤ 1000024*s := by
    exact abs_le.mpr ⟨by linarith only [h.close,ht.1],
      by linarith only [h.center,ht.2,h.pos]⟩
  have hb : ‖z‖+p ≤ 3/10000000000 := by linarith only [h.size.2,h.frame hz]
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) h.size.1)]
  have hi := mul_le_mul_of_nonneg_right ha (add_nonneg (norm_nonneg z) h.size.1.le)
  linarith only [hi,mul_le_mul_of_nonneg_left hb h.pos.le,h.pos]

theorem inner (he : |e| = 1) (hz : dist z c ≤ 24*s) (hy : s ≤ e*z.im) :
    dist z (pole p e) < span p := by
  rw [← sq_lt_sq₀ dist_nonneg (span_pos h.size).le,dist_pole p he]
  have hl := mul_le_mul (height_mem h.size).1 hy h.pos.le (height_pos h.size).le
  linarith only [hl,(abs_le.mp (h.variation hz)).2,h.pos]

theorem outer (he : |e| = 1) (hz : dist z c ≤ 24*s) (hy : e*z.im ≤ -s)
    (ht : t ∈ Icc (0:ℝ) (s/100)) :
    span p+t < dist z (pole p e) := by
  rw [← sq_lt_sq₀ (add_nonneg (span_pos h.size).le ht.1) dist_nonneg,dist_pole p he]
  have hl := mul_le_mul (height_mem h.size).1
    (show s ≤ -(e*z.im) by linarith only [hy]) h.pos.le (height_pos h.size).le
  have hr : 2*span p+t ≤ 1 := by
    linarith only [span_le h.size,ht.2,h.short,h.size.2]
  have hf := mul_le_mul_of_nonneg_right hr ht.1
  linarith only [hl,(abs_le.mp (h.variation hz)).1,h.pos,hf,ht.2]

theorem root_flat (he : |e| = 1) (hz : dist z c ≤ 24*s) (ht : t ∈ Icc (0:ℝ) (s/100))
    (hr : dist z (pole p e) = span p + t) : |z.im| ≤ s := by
  rw [← one_mul |z.im|,← he,← abs_mul]
  refine abs_le.mpr ⟨le_of_not_gt (fun h' => ?_),le_of_not_gt (fun h' => ?_)⟩
  · exact (h.outer he hz h'.le ht).ne hr.symm
  exact (h.inner he hz h'.le).not_ge ((le_add_of_nonneg_right ht.1).trans_eq hr.symm)

theorem slope_le_one (he : |e| = 1) (hz : dist z c ≤ 24*s) (hw : dist w c ≤ 24*s)
    (hr : dist z (pole p e) = dist w (pole p e)) : |z.im-w.im| ≤ |z.re-w.re| := by
  have hi : (2*height p)*((e*(z.im-w.im))) = ‖z‖^2-‖w‖^2 := by
    linarith only [dist_pole p he z,dist_pole p he w,congrArg (· ^ 2) hr]
  have hu := congrArg (abs : ℝ → ℝ) hi
  rw [abs_mul,abs_mul e,he,one_mul,abs_of_pos
    (mul_pos (by norm_num : (0:ℝ)<2) (height_pos h.size)),
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hu
  have hd := (abs_norm_sub_norm_le z w).trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im] at hd
  have hh : ‖z‖+‖w‖ ≤ 1/16 := by
    linarith only [h.frame hz,h.frame hw,h.size.2]
  have hd' := mul_le_mul hd hh (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hh' := mul_le_mul_of_nonneg_right (height_mem h.size).1 (abs_nonneg (z.im-w.im))
  linarith only [hu,hh',hd']

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
