module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At an endpoint of the fixed chord, exchanging the two sides
changes the sign of the spherical curvature. A planar ball of
sufficiently small radius gives a display on that opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Set Real Biarc Metric
open scoped RealInnerProductSpace

variable {p u t R l w : ℝ} {z y : ℂ}

def endpoint (p t : ℝ) : ℂ := ↑(t*p)

theorem endpoint_norm (hp : p ∈ small) (ht : |t| = 1) :
    ‖endpoint p t‖ = p := by
  rw [endpoint,Complex.norm_real,Real.norm_eq_abs,abs_mul,ht,one_mul,abs_of_pos hp.1]

theorem endpoint_mark (hp : p ∈ small) (hu : u ∈ angles) (ht : |t| = 1) :
    Mark p u (endpoint p t) := by
  refine ⟨hp,hu,?_⟩
  rw [value,endpoint_norm hp ht,sub_self,mul_zero,endpoint,Complex.ofReal_im,sub_zero]

theorem near_score (f : Frame) (hu : u ∈ angles) :
    |f.score (-u) (stereo y) - f.score (-u) (stereo z)| ≤ 13 * ‖y-z‖ := by
  have ht : ‖f.pole (-u)‖ ≤ 13 := by
    have h := norm_add_le f.normal ((-u) • f.base)
    rw [norm_smul,f.norm_base,f.norm_normal,Real.norm_eq_abs,abs_neg,mul_one] at h
    exact h.trans (by linarith only [abs_le_twelve hu])
  rw [Frame.score,Frame.score,sub_sub_sub_cancel_left,abs_sub_comm,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ht (contract y z) (norm_nonneg _) (by norm_num))

namespace Mark

def other (h : Mark p u z) (f : Frame) : Frame where
  base := stereo z
  normal := -(h.frame f).normal
  hand := f.hand
  bb := base_unit _
  nn := by rw [inner_neg_left,inner_neg_right,neg_neg,(h.frame f).nn]
  bn := by
    change ⟪(h.frame f).base,-(h.frame f).normal⟫ = 0
    rw [inner_neg_right,(h.frame f).bn,neg_zero]
  hh := f.hh

variable (h : Mark p u z) (f : Frame)

theorem other_score (y : ℂ) :
    (h.other f).score u (stereo y) = -(h.frame f).score (-u) (stereo y) := by
  rw [Frame.score_eq,Frame.score_eq]
  change u * (1 - ⟪stereo z,stereo y⟫) - ⟪-(h.frame f).normal,stereo y⟫ =
    -(-u * (1 - ⟪stereo z,stereo y⟫) - _)
  rw [inner_neg_left]
  ring

theorem other_arc : Hinge.arc (h.other f) u = {y | value p u y < 0} := by
  have hd := base_pos h.size
  have hr := root_pos h.size h.angle
  ext y
  rw [Hinge.arc,mem_ofPred_eq,h.other_score,h.score_eq,← mul_neg,
    mul_pos_iff_of_pos_left (by positivity),neg_pos]
  rfl

theorem score_height (hy : y ∈ cap p u) :
    (h.frame f).score (-u) (stereo y) ∈ Ioc 0 (13*dist y z) := by
  have he : (h.frame f).score (-u) (stereo z) = 0 := by rw [h.score_eq,h.zero,mul_zero]
  have ht := near_score (y := y) (z := z) (h.frame f) h.angle
  rw [he,sub_zero] at ht
  have hi : y ∈ Hinge.arc (h.frame f) (-u) := by rw [h.arc_eq]; exact hy.2
  exact ⟨hi,(le_abs_self _).trans (ht.trans_eq (by rw [dist_eq_norm]))⟩

theorem display (hz : ‖z‖ ≤ 1/10) (hl : l ≤ 1/10)
    (hr : 2*l ≤ R) (ht : t ≤ l/1000000) (hw : 13*t ≤ w) :
    Hinge.Display (h.other f) u l w (ball z R) (cap p u ∩ ball z R ∩ ball z t) := by
  refine ⟨h.anchor f (hz.trans (by norm_num)),isOpen_ball,
    (near_mark h f hz hl).trans (ball_subset_ball hr),
    ((cap_open _ _).inter isOpen_ball).inter isOpen_ball,?_,?_⟩
  · rintro y ⟨_,hy⟩
    change ‖stereo y-stereo z‖ < l/1000000
    rw [mem_ball,dist_eq_norm] at hy
    exact (contract _ _).trans_lt (hy.trans_le ht)
  rintro y ⟨⟨hy,_⟩,he⟩
  rw [h.other_score]
  obtain ⟨ha,hb⟩ := h.score_height f hy
  have ht' := mem_ball.mp he
  constructor <;> linarith only [ha,hb,ht',hw]

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
