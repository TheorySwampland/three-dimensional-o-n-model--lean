module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Thickness
import Mathlib.Tactic.Linarith

/-! Moving one aperture from a real pivot. The shoulder opposite
the pivot can lie on either arc. The chosen scale ensures that it
never straddles the other aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


def pivot (e r : ℝ) : ℂ := (e*r : ℝ)

theorem pivot_norm (he : |e| = 1) (hr : 0 ≤ r) : ‖pivot e r‖ = r := by
  rw [pivot,Complex.norm_real,Real.norm_eq_abs,abs_mul,he,one_mul,abs_of_nonneg hr]

theorem pivot_im (e r : ℝ) : (pivot e r).im = 0 := Complex.ofReal_im _

theorem pivot_shift (he : |e| = 1) (r : ℝ) (z : ℂ) :
    e * (Edge.coord (pivot e r) 1 z).re = e*z.re-r := by
  rw [real_re,pivot,Complex.ofReal_re,mul_sub,← mul_assoc,← sq,
    show e^2 = 1 by rw [← sq_abs,he,one_pow],one_mul]

theorem pivot_dist (he : |e| = 1) (r : ℝ) (z : ℂ) :
    dist z (pivot e r) ≤ |e*z.re-r|+|z.im| := by
  have hu := Complex.norm_le_abs_re_add_abs_im (Edge.coord (pivot e r) 1 z)
  rw [Edge.norm_coord,real_im (pivot_im e r)] at hu
  rw [← pivot_shift he,abs_mul,he,one_mul]
  exact hu

structure Step (p t e a r v s : ℝ) : Prop where
  site : Site p (pivot e r) s
  unit : |e| = 1
  given : 0 ≤ a
  base : 0 ≤ r
  next : r ≤ v
  length : v-r ≤ s
  left : r+a ≤ 12*s ∨ 18*s ≤ r+a
  right : 24*s ≤ p-r ∨ p-r ≤ s ∧ 26*s ≤ t

namespace Step

variable (h : Step p t e a r v s)

include h

theorem reaches : p-r ≤ 1000000*s := by
  simpa only [pivot_norm h.unit h.base] using h.site.close

theorem slab_inside : slab p e r v ⊆ closedBall (pivot e r) (6*s) := by
  intro z hz
  have hx : r ≤ e*z.re := by simpa only [neg_neg] using hz.2.1.le
  have hx' : r ≤ |z.re| := by
    have hi := le_abs_self (e*z.re)
    rw [abs_mul,h.unit,one_mul] at hi
    exact hx.trans hi
  obtain ⟨hl,hu⟩ := height_bound h.site.size hz.1
  have hd := sub_nonneg.mpr ((Complex.abs_re_le_norm z).trans hl)
  have hm := mul_le_mul_of_nonneg_right h.site.size.2 hd
  have ht : |z.im| ≤ s := by linarith only [h.reaches,hu,hm,hx',h.site.pos]
  refine mem_closedBall.mpr ((pivot_dist h.unit r z).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  linarith only [h.site.pos,ht,show e*z.re < v from hz.2.2,h.length]

theorem left_near (hz : z ∈ Edge.band (pivot e r) 1 s (-e)) :
    ‖z‖ ≤ p := by
  have hx := hz.1
  rw [neg_mul,pivot_shift h.unit] at hx
  have hy := hz.2
  rw [real_im (pivot_im e r)] at hy
  have hp := h.site.center
  rw [pivot_norm h.unit h.base] at hp
  have ha : |z.re| ≤ p-3*s := by
    rw [← one_mul |z.re|,← h.unit,← abs_mul]
    exact abs_le.mpr ⟨by linarith only [hx.2,h.base,h.site.short,h.site.pos],
      by linarith only [hx.1,hp,h.site.pos]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [ha,hy])

theorem left_shoulder :
    Nonempty (Edge.Shoulder (shown p e a r) (pivot e r) 1 s (-e)) := by
  have he : |-e| = 1 := by rw [abs_neg,h.unit]
  rcases h.left with hl|hl
  · refine h.site.lower_shoulder he fun z hz => ?_
    have hx := hz.1
    rw [neg_mul,pivot_shift h.unit] at hx
    have hu : z ∉ strip e a r := fun hi => by linarith only [hx.1,hl,hi.1]
    refine ⟨fun hi => hi.2.resolve_right hu,fun hi => ⟨⟨hi.1,?_⟩,.inl hi⟩⟩
    exact (show 0 < Chord.value p (-12) z from hi.2).trans_le
      (near_mono h.site.size left_angle right_angle (by norm_num) (h.left_near hz))
  refine h.site.upper_shoulder he fun z hz => ⟨fun hi => hi.1,fun hi => ⟨hi,.inr ?_⟩⟩
  have hx := hz.1
  rw [neg_mul,pivot_shift h.unit] at hx
  exact ⟨by linarith only [hx.2,hl],by linarith only [hx.1,h.site.pos]⟩

theorem right_shoulder :
    Nonempty (Edge.Shoulder (shown p e a r) (pivot e r) 1 s e) := by
  rcases h.right with hl|hl
  · refine h.site.lower_shoulder h.unit fun z hz => ?_
    have ht := band_frame h.unit h.site.pos hz
    have hh := dist_triangle z (pivot e r) 0
    rw [dist_zero_right,dist_zero_right,pivot_norm h.unit h.base] at hh
    have hp : ‖z‖ ≤ p := by linarith only [ht,hl,hh]
    have hx := hz.1
    rw [pivot_shift h.unit] at hx
    have hu : z ∉ strip e a r := fun hi => by linarith only [hx.1,h.site.pos,hi.2]
    refine ⟨fun hi => hi.2.resolve_right hu,fun hi => ⟨⟨hi.1,?_⟩,.inl hi⟩⟩
    exact (show 0 < Chord.value p (-12) z from hi.2).trans_le
      (near_mono h.site.size left_angle right_angle (by norm_num) hp)
  refine h.site.upper_shoulder h.unit fun z hz => ⟨fun hi => hi.1,fun hi =>
    ⟨hi,.inl ⟨hi.1,?_⟩⟩⟩
  have hx := hz.1
  rw [pivot_shift h.unit] at hx
  have hn := le_abs_self (e*z.re)
  rw [abs_mul,h.unit,one_mul] at hn
  have hp : p ≤ ‖z‖ := by linarith only [hx.1,hl.1,h.site.pos,hn,Complex.abs_re_le_norm z]
  exact (show 0 < Chord.value p 12 z from hi.2).trans_le
    (far_mono h.site.size left_angle right_angle (by norm_num) hp)

theorem shoulders : Edge.Sides (shown p e a r) (pivot e r) 1 s := by
  refine ⟨h.site.pos,shown_open _ _ _ _,fun _ hz hc => shown_flat h.site hz hc,?_⟩
  intro d hd
  have hi : d = e ∨ d = -e := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with rfl|rfl <;>
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.unit with he|he <;>
      simp [he]
  rcases hi with rfl|rfl
  · exact h.right_shoulder
  exact h.left_shoulder

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
