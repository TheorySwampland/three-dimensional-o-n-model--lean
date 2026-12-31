module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Cut
import Mathlib.Tactic.Linarith

/-! The thin shell used for the inserted condition can only
meet the transverse strip in the two prescribed neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (inset)

theorem norm_gap (hp : p ∈ Chord.small) (hx : |z.re| ≤ p) (hz : ‖z‖ ≤ 2*p) :
    |‖z‖^2-p^2| ≤ (3/10000000000)*(p-|z.re|+|z.im|) := by
  have hy : |‖z‖-p| ≤ p-|z.re|+|z.im| := abs_le.mpr
    ⟨by linarith only [Complex.abs_re_le_norm z,abs_nonneg z.im],
     by linarith only [hx,Complex.norm_le_abs_re_add_abs_im z]⟩
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) hp.1.le)]
  exact mul_le_mul (by linarith only [hz,hp.2]) hy (abs_nonneg _) (by norm_num)

theorem pole_bound (hp : p ∈ Chord.small) (he : |e| = 1) (hz : ‖z‖ ≤ 2*p) :
    dist z (pole p e) + span p ≤ 1 := by
  have hh := dist_triangle z 0 (pole p e)
  rw [dist_zero_right,dist_zero_left,norm_pole hp he] at hh
  linarith only [hh,(height_mem hp).2,span_le hp,hz,hp.2]

namespace Wide

variable (h : Wide p b)

include h

theorem shell (hx : |z.re| ≤ p) (hz : ‖z‖ ≤ 2*p)
    (hd : distance p z ∈ Ioc (0:ℝ) (9*b)) :
    |z.im| ≤ 8*(9*b+(3/10000000000)*(p-|z.re|+|z.im|)) := by
  have hp := h.size
  have hy : z.im < 0 := by
    have hi : z ∈ inset (distance p) 0 := hd.1
    rw [initial hp] at hi
    have hr : 0 < Chord.value p 12 z := hi.2.2
    have hl : 0 < Chord.value p (-12) z := hi.1.2
    rw [Chord.value,slope_neg] at hl
    rw [Chord.value] at hr
    linarith only [hl,hr]
  rw [abs_of_neg hy]
  have he := abs_le.mp (norm_gap hp hx hz)
  rw [abs_of_neg hy] at he
  have hl := mul_le_mul_of_nonneg_right (height_mem hp).1 (neg_nonneg.mpr hy.le)
  have hb := hd.2
  rw [distance,min_le_iff,min_le_iff] at hb
  rcases hb with ht|ht|ht
  · linarith only [h.room,h.pos,hz,ht]
  · have hi := mul_le_mul ht (pole_bound hp abs_one hz)
      (add_nonneg dist_nonneg (span_pos hp).le) (mul_nonneg (by norm_num) h.pos.le)
    linarith only [hi,dist_pole p abs_one z,hl,he.1]
  have ha : |(-1:ℝ)| = 1 := by norm_num
  have hi := mul_le_mul ht (pole_bound hp ha hz)
    (add_nonneg dist_nonneg (span_pos hp).le) (mul_nonneg (by norm_num) h.pos.le)
  linarith only [hi,dist_pole p ha z,hl,he.2]

theorem shell_position (hd : distance p z ∈ Ioc (0:ℝ) (9*b)) (hu : |cut p b z| ≤ 51*b) :
    abs (|z.re|-center p b) ≤ 51*b ∧ |z.im| ≤ 100*b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (soften_bound h.pos hu)
  obtain ⟨hx,hy⟩ := max_le_iff.mp h₂
  have hh : |z.re| ≤ p := by
    unfold center at hx
    linarith only [hx,h.pos]
  have hz : ‖z‖ ≤ 2*p := by
    linarith only [hh,hy,Complex.norm_le_abs_re_add_abs_im z,h.pos,h.room]
  have he := h.shell hh hz hd
  have ht : -(51*b) ≤ |z.re|-center p b := by
    rcases le_max_iff.mp h₁ with hl|hl
    · exact hl
    linarith only [hl,he,h.room,h.pos,abs_nonneg z.re]
  refine ⟨abs_le.mpr ⟨ht,hx⟩,?_⟩
  unfold center at ht
  linarith only [ht,he,h.pos]

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
