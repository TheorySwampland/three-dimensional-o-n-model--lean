module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Both signed radii stay away from zero. The junction stays strictly
between the two endpoints throughout the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p t : ℝ} {j : End}

def meet (p t : ℝ) := t * sin (angle p t)

theorem negative (hp : Small p) (ht : t ∈ range p .inner) :
    other p t ∈ Icc (-4:ℝ) (-1/2) := by
  have hd : pole p - t < 0 := by linarith only [(inner_mem ht).1]
  have hl : -3 ≤ 101/100 + (1/10000)/(pole p-t) := by
    rw [← sub_le_iff_le_add',le_div_iff_of_neg hd]
    linarith only [(inner_mem ht).1]
  have hu : 101/100 + (1/10000)/(pole p-t) ≤ -1/2 := by
    rw [← le_sub_iff_add_le',div_le_iff_of_neg hd]
    linarith only [(inner_mem ht).2]
  rw [other]
  constructor
  · exact le_trans (by linarith only [hp.square] : (-4:ℝ) ≤ (1+p^2)*(-3))
      (mul_le_mul_of_nonneg_left hl (by positivity))
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by linarith only [sq_nonneg p])

theorem positive (hp : Small p) (ht : t ∈ range p .outer) :
    other p t ∈ Icc (1:ℝ) 2 := by
  have hd : 0 < pole p - t := by linarith only [hp.pole_mem.1,(outer_mem ht).2]
  have hu : 101/100 + (1/10000)/(pole p-t) ≤ 3/2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    linarith only [hp.pole_mem.1,(outer_mem ht).2]
  rw [other]
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith only [sq_nonneg p])
      (by linarith only [show 0 < (1/10000)/(pole p-t) by positivity])
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by linarith only [hp.square])

theorem other_size (hp : Small p) (ht : t ∈ range p j) :
    |other p t| ∈ Icc (1/2:ℝ) 4 := by
  cases j with
  | inner =>
    have he := negative hp ht
    rw [abs_of_nonpos (by linarith only [he.2] : other p t ≤ 0)]
    exact ⟨by linarith only [he.2],by linarith only [he.1]⟩
  | outer =>
    have he := positive hp ht
    rw [abs_of_nonneg (by linarith only [he.1] : 0 ≤ other p t)]
    exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem deflection (hp : Small p) (ht : t ∈ range p j) :
    angle p t ∈ Icc (p/100) (252/125*p) := by
  have hx := q_range hp ht
  have hq : 0 < q p t := (by linarith only [hp.pos,hx.1])
  have hq' : q p t ≤ 1 := by linarith only [hx.2,hp.bound]
  change tilt (q p t) ∈ _
  constructor
  · apply le_trans _ (sin_le (mul_nonneg zero_le_two (arctan_pos.mpr hq).le))
    change p/100 ≤ sin (tilt (q p t))
    rw [sin_tilt,le_div_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ hq.le hq' 2
    linarith only [hx.1,mul_le_mul_of_nonneg_left hh hp.pos.le]
  unfold tilt
  linarith only [arctan_le_self hq.le,hx.2]

theorem meet_mem (hp : Small p) (ht : t ∈ range p j) :
    meet p t ∈ Ioo 0 (2*p) := by
  have hd := deflection hp ht
  have ha : 0 < angle p t := by linarith only [hp.pos,hd.1]
  have hb : angle p t < π := by linarith only [hd.2,hp.bound,pi_gt_three]
  unfold meet
  refine ⟨mul_pos (hp.positive ht) (sin_pos_of_pos_of_lt_pi ha hb),?_⟩
  have hu := (mul_le_mul_of_nonneg_left ((sin_le ha.le).trans hd.2) (hp.positive ht).le).trans
    (mul_le_mul_of_nonneg_right (hp.radius ht).2 (by have := hp.pos; positivity))
  linarith only [hu,hp.pos]

theorem meet_continuous (hp : Small p) (j : End) :
    ContinuousOn (meet p) (range p j) := by
  have h₀ (t) (ht : t ∈ range p j) : pole p + 1/100 - t ≠ 0 :=
    (show 0 < den p t from lt_of_lt_of_le (by norm_num) (den_range hp ht).1).ne'
  have hd : ContinuousOn (fun t => (1/100 : ℝ)/(pole p + 1/100 - t)) (range p j) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) h₀
  exact continuousOn_id.mul (continuous_sin.comp_continuousOn
    (continuousOn_const.mul (continuous_arctan.comp_continuousOn (continuousOn_const.mul hd))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
