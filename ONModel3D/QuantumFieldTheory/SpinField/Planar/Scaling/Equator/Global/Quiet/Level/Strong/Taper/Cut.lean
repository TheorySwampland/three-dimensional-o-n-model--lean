module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Panel
import Mathlib.Tactic.Linarith

/-! The transverse coordinate is unchanged at the slit and
grows more slowly farther out. This leaves space for a circular
frame while keeping the entire remote observer outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (lip_shift lip_abs)

def center (p b : ℝ) := p-500000*b

def box (p b : ℝ) (z : ℂ) := max (|z.re|-center p b) (|z.im|-p/2)

def soften (b a : ℝ) := min (max a (a/1000-60*b)) (a/1000+60*b)

def cut (p b : ℝ) (z : ℂ) := soften b (box p b z)

theorem soften_lower (hb : 0 < b) (h : 200000*b ≤ a) : 120*b < soften b a := by
  refine lt_min (lt_max_of_lt_left ?_) ?_ <;> linarith only [hb,h]

theorem soften_upper (hb : 0 < b) (h : a ≤ -(200000*b)) : soften b a < -(120*b) :=
  min_lt_of_right_lt (by linarith only [hb,h])

theorem soften_bound (hb : 0 < b) (h : |soften b a| ≤ 51*b) : |a| ≤ 51*b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [soften,le_min_iff] at hl
  rw [soften,min_le_iff] at hu
  refine abs_le.mpr ⟨?_,?_⟩
  · rcases le_max_iff.mp hl.1 with h|h
    · exact h
    linarith only [h,hb]
  rcases hu with h|h
  · exact (le_max_left _ _).trans h
  linarith only [h,hb]

theorem soften_small (hb : 0 < b) (h : |a| ≤ 24000*b) : |soften b a| < 110*b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine abs_lt.mpr ⟨lt_min (lt_max_of_lt_right ?_) ?_,min_lt_of_right_lt ?_⟩ <;>
    linarith only [hl,hu,hb]

theorem box_lip (p b : ℝ) : LipschitzWith 1 (box p b) := by
  have hx : LipschitzWith 1 Complex.re :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      rw [Real.dist_eq,← Complex.sub_re,dist_eq_norm]
      simpa using Complex.abs_re_le_norm (x-y)
  have hy : LipschitzWith 1 Complex.im :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      rw [Real.dist_eq,← Complex.sub_im,dist_eq_norm]
      simpa using Complex.abs_im_le_norm (x-y)
  unfold box
  simpa only [max_self] using
    (lip_shift (lip_abs hx) (center p b)).max (lip_shift (lip_abs hy) (p/2))

theorem cut_lip (p b : ℝ) : LipschitzWith 1 (cut p b) := by
  have hf := box_lip p b
  have hi : LipschitzWith 1 (fun z => box p b z / 1000) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => le_trans ?_ (hf.dist_le_mul x y)
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [abs_nonneg (box p b x-box p b y)]
  unfold cut soften
  simpa only [max_self,sub_neg_eq_add] using
    (hf.max (lip_shift hi (60*b))).min (lip_shift hi (-(60*b)))

structure Wide (p b : ℝ) : Prop where
  size : p ∈ Chord.small
  pos : 0 < b
  room : 2000000*b < p

namespace Wide

variable (h : Wide p b)

include h

theorem positive : 1000000*b ≤ center p b := by
  unfold center
  linarith only [h.pos,h.room]

theorem center_le : center p b ≤ p := sub_le_self _ (by linarith only [h.pos])

theorem near (hz : cut p b z ≤ 120*b) : ‖z‖ ≤ 48 := by
  have hh : box p b z ≤ 200000*b :=
    le_of_not_gt fun ha => (soften_lower h.pos ha.le).not_ge hz
  obtain ⟨hx,hy⟩ := max_le_iff.mp hh
  linarith only [hx,hy,Complex.norm_le_abs_re_add_abs_im z,h.center_le,h.room,h.size.2]

theorem far (hz : p ≤ |z.re|) : 120*b < cut p b z := by
  refine soften_lower h.pos (le_max_of_le_left ?_)
  unfold center
  linarith only [hz,h.pos]

theorem away (hz : z ∉ closure (domain p)) : 120*b < cut p b z := by
  have hl : 4*p ≤ ‖z‖ :=
    le_of_not_gt fun h' => hz (subset_closure (mem_ball_zero_iff.mpr h'))
  refine soften_lower h.pos (le_of_not_gt fun hh => ?_)
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hh
  linarith only [hx,hy,hl,h.center_le,h.room,h.pos,Complex.norm_le_abs_re_add_abs_im z]

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
