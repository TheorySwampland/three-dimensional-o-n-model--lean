module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Down
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The observation lies within a prescribed distance of both
support circles. Short vertical shifts therefore enter and leave
the graph in either pivot chart, independently of the clipping arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc
open scoped RealInnerProductSpace

variable {f : Frame} {p q : Support} {r t d s w : ℝ} {z : ℂ} {Y D : Set Space}

namespace Support

theorem displacement (p : Support) (f : Frame) (z : ℂ) (t : ℝ) :
    p.score (chart f (down z t)) * (4+‖down z t‖^2) =
      p.score (chart f z) * (4+‖z‖^2) +
        t*(4*p.vertical f+p.radial f*(t-2*z.im)) := by
  rw [equation,equation,down_sq,down_re,down_im]
  ring

theorem Visible.factor (h : p.Visible f r) (hz : ‖z‖ ≤ r) (ht : |t| ≤ r) :
    1 ≤ 4*p.vertical f+p.radial f*(t-2*z.im) := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hh : |t-2*z.im| ≤ 3*r := abs_le.mpr
    ⟨by linarith only [hi.2,(abs_le.mp ht).1],by linarith only [hi.1,(abs_le.mp ht).2]⟩
  have hm := mul_le_mul h.bound hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  linarith only [(abs_le.mp hm).1,h.direction,h.scale.2]

theorem Visible.cross (h : p.Visible f r) (hz : ‖z‖ ≤ r) (hw : 0 < w)
    (ht : 8*w ≤ r) (hy : |p.score (chart f z)| ≤ w) :
    chart f (down z (8*w)) ∈ p.lower ∧ chart f (down z (-(8*w))) ∉ p.lower := by
  have hb : 4+‖z‖^2 ≤ 5 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hz.trans h.scale.2) 2]
  have hh := mul_le_mul hy hb (by positivity) hw.le
  rw [← abs_of_pos (by positivity : 0 < 4+‖z‖^2),← abs_mul] at hh
  have hp : 0 < 8*w := by positivity
  have h₁ := h.factor hz (t := 8*w) (by rwa [abs_of_pos hp])
  have h₂ := h.factor hz (t := -(8*w)) (by rwa [abs_neg,abs_of_pos hp])
  constructor
  · change 0 < p.score (chart f (down z (8*w)))
    rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖down z (8*w)‖^2),displacement]
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,(abs_le.mp hh).1,hw]
  change ¬ 0 < p.score (chart f (down z (-(8*w))))
  rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖down z (-(8*w))‖^2),displacement]
  linarith only [mul_le_mul_of_nonneg_left h₂ hp.le,(abs_le.mp hh).2,hw]

end Support

structure Sight (f : Frame) (p q : Support) (Y : Set Space) (r d s w : ℝ) : Prop where
  width : 0 < w
  small : 16*w ≤ r
  angle : 0 < d
  near : ∀ y ∈ Y, ‖y-f.base‖ < r/4
  far : ∀ y ∈ Y, 2*s ≤ ‖y-f.base‖
  right : ∀ y ∈ Y, 3*‖y-f.base‖ < 4*⟪f.tangent,y⟫
  space : ∀ y ∈ Y, 128*w ≤ d*‖y-f.base‖
  floor : ∀ y ∈ Y, |p.score y| ≤ w
  roof : ∀ y ∈ Y, |q.score y| ≤ w

namespace Sight

variable (h : Sight f p q Y r d s w)
include h

theorem reverse : Sight (opposite f) p.reverse q.reverse Y r d s w :=
  ⟨h.width,h.small,h.angle,h.near,h.far,by rw [opposite_tangent]; exact h.right,h.space,
    fun y hy => by rw [Support.score_reverse,abs_neg]; exact h.floor y hy,
    fun y hy => by rw [Support.score_reverse,abs_neg]; exact h.roof y hy⟩

theorem observe (hr : r ≤ 1/100) : Local f Y :=
  fun y hy => by linarith only [h.near y hy,hr]

theorem away : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s)) :=
  disjoint_left.mpr fun _ hz hy =>
    (mem_ball_zero_iff.mp hy).not_ge ((h.far _ hz).trans (chart_close _ _))

theorem radius (hr : r ≤ 1) (hy : chart f z ∈ Y) : ‖z‖ < r/2 := by
  have hh := patch_norm (f := f) (r := r/4) (z := z) (by linarith only [hr])
    (mem_ball.mpr (by rw [dist_eq_norm]; exact h.near _ hy))
  linarith only [hh]

theorem forward (hr : r ≤ 1) (hy : chart f z ∈ Y) : ‖z‖/2 < z.re := by
  have hh := h.right _ hy
  have he : ‖chart f z-f.base‖^2 = 4*‖z‖^2/(4+‖z‖^2) := by
    rw [← chart_zero f,chart_dist,← axis_base 0]
    exact Strong.Hinge.axial_chord f z
  have hi : 3/4*‖z‖ ≤ ‖chart f z-f.base‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),he,le_div_iff₀ (by positivity)]
    have hb : ‖z‖^2 ≤ 1 := by
      linarith only [pow_le_pow_left₀ (norm_nonneg z) (h.radius hr hy).le 2,
        pow_le_pow_left₀ ((norm_nonneg z).trans (h.radius hr hy).le) (show r/2 ≤ 1 by linarith only [hr]) 2]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖),sq_nonneg ‖z‖]
  rw [chart_tangent,stereo_one,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hh
  linarith only [hi,hh,norm_nonneg z,mul_nonneg (norm_nonneg (chart f z-f.base)) (sq_nonneg ‖z‖)]

theorem band (hp : p.Visible f r) (hq : q.Visible f r)
    (hi : p.lower ∩ q.lower ⊆ D) (ho : D ⊆ p.lower ∪ q.lower) :
    Band (chart f ⁻¹' D) (chart f ⁻¹' Y) r d := by
  have hr : r ≤ 1 := by linarith only [hp.scale.2]
  have step (z : ℂ) (hz : chart f z ∈ Y) (t : ℝ) (ht : |t| = 8*w) :
      ‖down z t‖ < r ∧ ‖down z t-z‖ ≤ d*‖z‖/16 := by
    have hd : ‖down z t-z‖ = 8*w := by
      rw [down,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_neg,Complex.norm_I,mul_one,ht]
    have hh := norm_sub_le_norm_sub_add_norm_sub (down z t) z 0
    rw [sub_zero,sub_zero,hd] at hh
    rw [hd]
    exact ⟨by linarith only [hh,h.radius hr hz,h.small],
      by linarith only [h.space _ hz,mul_le_mul_of_nonneg_left (chart_close f z) h.angle.le]⟩
  have ht : 8*w ≤ r := by linarith only [h.width,h.small]
  have hu : 0 < 8*w := mul_pos (by norm_num) h.width
  have hm (z : ℂ) (hz : chart f z ∈ Y) : ‖z‖ ≤ r := by linarith only [h.radius hr hz,hp.scale.1]
  refine ⟨fun z hz => (h.radius hr hz).trans (half_lt_self hp.scale.1),
    fun _ hz => h.forward hr hz,?_,?_⟩
  · intro z hz
    refine ⟨down z (8*w),hi ⟨?_,?_⟩,step z hz _ (abs_of_pos hu)⟩
    · exact (hp.cross (hm z hz) h.width ht (h.floor _ hz)).1
    exact (hq.cross (hm z hz) h.width ht (h.roof _ hz)).1
  intro z hz
  refine ⟨down z (-(8*w)),fun hh => ?_,step z hz _ (by rw [abs_neg,abs_of_pos hu])⟩
  exact (ho hh).elim (hp.cross (hm z hz) h.width ht (h.floor _ hz)).2
    (hq.cross (hm z hz) h.width ht (h.roof _ hz)).2

end Sight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
