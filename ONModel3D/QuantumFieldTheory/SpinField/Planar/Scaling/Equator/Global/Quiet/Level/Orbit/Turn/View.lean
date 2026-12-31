module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coefficient estimates for a hemispherical support in a pivot
chart. The support may pass right through the pivot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Biarc Pivot Pivot.Support
open scoped RealInnerProductSpace

variable {f : Frame} {p q : Pivot.Support} {r t d s w : ℝ} {z : ℂ} {Y D : Set Space}

structure View (p : Pivot.Support) (f : Frame) (r : ℝ) : Prop where
  scale : r ∈ Ioc (0:ℝ) (1/10^22)
  direction : 1/2 ≤ p.vertical f
  bound : |p.radial f| ≤ 100
  tilt : |p.horizontal f| ≤ 1/10^19
  offset : |p.score f.base| ≤ r/1000
  central : p.cut = 0

theorem View.pos (h : View p f r) : 0 < p.vertical f := by
  linarith only [h.direction]

theorem View.good (h : View p f r) : Turn.Support (p.curve f) r := by
  have hp := h.pos
  unfold curve
  refine ⟨h.scale,?_,?_,?_,?_⟩
  · change |p.radial f / (4*p.vertical f)| ≤ 100
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*p.vertical f),
      div_le_iff₀ (by positivity)]
    linarith only [h.bound,h.direction]
  · change |-p.horizontal f / p.vertical f| ≤ 1/10^18
    rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h.tilt,h.direction]
  · change |p.score f.base / p.vertical f| ≤ r/100
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h.offset,mul_le_mul_of_nonneg_left h.direction h.scale.1.le,h.scale.1]

  intro he
  change p.radial f / (4*p.vertical f) = 0 at he
  have hh := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  change p.score f.base / p.vertical f = 0
  rw [radial,h.central,zero_add] at hh
  rw [score,h.central,hh,sub_zero,zero_div]

theorem View.lower (h : View p f r) :
    chart f ⁻¹' p.lower = (p.curve f).lower := by
  ext z
  change 0 < p.score (chart f z) ↔ 0 < p.radial f / (4*p.vertical f)*‖z‖^2 +
    (-p.horizontal f / p.vertical f)*z.re + p.score f.base / p.vertical f - z.im
  have hp := h.pos
  rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖z‖^2),p.equation]
  have he : p.radial f/(4*p.vertical f)*‖z‖^2 + (-p.horizontal f/p.vertical f)*z.re +
      p.score f.base/p.vertical f - z.im =
      (p.radial f*‖z‖^2 - 4*p.horizontal f*z.re + 4*p.score f.base - 4*p.vertical f*z.im) /
        (4*p.vertical f) := by
    field_simp
    ring
  rw [he,div_pos_iff_of_pos_right (by positivity)]

theorem View.opposite (h : View p f r) :
    View p.reverse (Pivot.opposite f) r := by
  have hh : p.reverse.radial (Pivot.opposite f) = -p.radial f := by
    simp [radial,reverse,Pivot.opposite,inner_neg_left]
    ring
  refine ⟨h.scale,?_,by rw [hh,abs_neg]; exact h.bound,?_,?_,by rw [reverse,h.central,neg_zero]⟩
  · change 1/2 ≤ ⟪-p.pole,-f.normal⟫
    rw [inner_neg_left,inner_neg_right,neg_neg]
    exact h.direction
  · rw [Pivot.Support.horizontal,opposite_tangent,reverse,inner_neg_left,abs_neg]
    exact h.tilt
  rw [score_reverse,abs_neg]
  exact h.offset

theorem View.widen {a : Pivot.Support} (h : View a f r)
    (ht : r ≤ t) (hu : t ≤ 1/10^22) : View a f t :=
  ⟨⟨h.scale.1.trans_le ht,hu⟩,h.direction,h.bound,h.tilt,
    h.offset.trans (by linarith only [ht]),h.central⟩

theorem View.factor (h : View p f r) (hz : ‖z‖ ≤ r) (ht : |t| ≤ r) :
    1 ≤ 4*p.vertical f+p.radial f*(t-2*z.im) := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hh : |t-2*z.im| ≤ 3*r := abs_le.mpr
    ⟨by linarith only [hi.2,(abs_le.mp ht).1],by linarith only [hi.1,(abs_le.mp ht).2]⟩
  have hm := mul_le_mul h.bound hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  linarith only [(abs_le.mp hm).1,h.direction,h.scale.2]

theorem View.cross (h : View p f r) (hz : ‖z‖ ≤ r) (hw : 0 < w)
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

theorem band (h : Sight f p q Y r d s w) (hp : View p f r) (hq : View q f r)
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


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
