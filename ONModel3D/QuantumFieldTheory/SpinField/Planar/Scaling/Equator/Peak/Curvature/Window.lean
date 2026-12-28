module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Moment
import Mathlib.Tactic.Linarith

/-! The actual integral uses a signed lower cutoff and a smooth upper
cutoff. It is unchanged if both Taylor terms are removed after applying
the upper cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

/-- Smooth upper cutoff, equal to one up to half the upper radius. -/
def upper (x s : ℝ) : ℝ := smoothTransition (2 * (1 - s / exp x))

theorem upper_one {x s : ℝ} (hs : 2 * s ≤ exp x) : upper x s = 1 := by
  apply smoothTransition.one_of_one_le
  have ht : s / exp x ≤ 1 / 2 := (div_le_iff₀ (exp_pos _)).mpr (by linarith only [hs])
  linarith only [ht]

theorem upper_zero {x s : ℝ} (hs : exp x ≤ s) : upper x s = 0 := by
  apply smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonneg_of_nonpos two_pos.le
    (sub_nonpos.mpr ((one_le_div (exp_pos _)).mpr hs))

namespace Cutoff

def reading (w : Cutoff) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  π ^ 2 * ∫ s in Ioi (0 : ℝ), dilate (exp (-x)) w.w s *
    ((upper x s * f s) * s ^ (-(5 / 2) : ℝ))

def adjusted (w : Cutoff) (x : ℝ) (f : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  dilate (exp (-x)) w.w s * regular (fun t => upper x t * f t) a b s

private def affine (w : Cutoff) (x a b s : ℝ) : ℝ :=
  a * (dilate (exp (-x)) w.w s * s ^ (-(5 / 2) : ℝ)) +
    b * (dilate (exp (-x)) w.w s * s ^ (-(3 / 2) : ℝ))

private theorem affine_integral (w : Cutoff) (x a b : ℝ) :
    IntegrableOn (w.affine x a b) (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), w.affine x a b s) = 0 := by
  have hi := (w.integrable (exp_pos (-x)) (show -(5 / 2 : ℝ) < -1 by norm_num)).const_mul a
  have hj := (w.integrable (exp_pos (-x)) (show -(3 / 2 : ℝ) < -1 by norm_num)).const_mul b
  refine ⟨hi.add hj, ?_⟩
  unfold affine
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]
  change a * moment (dilate (exp (-x)) w.w) _ + b * moment (dilate (exp (-x)) w.w) _ = 0
  rw [moment_dilate _ _ (exp_pos _), moment_dilate _ _ (exp_pos _), w.constant, w.linear]
  ring

theorem reading_eq (w : Cutoff) {x a b : ℝ} {f : ℝ → ℝ}
    (h : IntegrableOn (w.adjusted x f a b) (Ioi 0)) :
    w.reading x f = π ^ 2 * ∫ s in Ioi (0 : ℝ), w.adjusted x f a b s := by
  obtain ⟨hi, hz⟩ := w.affine_integral x a b
  unfold reading
  congr 1
  calc
    _ = ∫ s in Ioi (0 : ℝ), w.adjusted x f a b s + w.affine x a b s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only [adjusted, regular, affine]
      have hr : s ^ (-(3 / 2) : ℝ) = s ^ (-(5 / 2) : ℝ) * s := by
        rw [← Real.rpow_add_one (ne_of_gt hs), show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num]
      rw [hr]
      ring
    _ = _ := by rw [integral_add h hi, hz, add_zero]

theorem adjusted_measurable (w : Cutoff) (x a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (w.adjusted x f a b) := by
  have hl : Continuous (dilate (exp (-x)) w.w) :=
    w.smooth.continuous.comp (continuous_id.div_const _)
  have hu : Continuous (upper x) :=
    smoothTransition.continuous.comp (continuous_const.mul
      (continuous_const.sub (continuous_id.div_const _)))
  exact hl.measurable.mul (((hu.measurable.mul hf).sub
    (measurable_const.add (measurable_const.mul measurable_id))).mul
      (measurable_id.pow_const (-(5 / 2) : ℝ)))

/-- On any fixed positive curvature both cutoffs eventually equal one. -/
theorem tendsto_adjusted (w : Cutoff) {x a b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    {s A B v : ℝ} (hx : Tendsto x atTop atTop) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hs : 0 < s)
    (hf : Tendsto (fun n => f n s) atTop (𝓝 v)) :
    Tendsto (fun n => w.adjusted (x n) (f n) (a n) (b n) s) atTop
      (𝓝 ((v - (A + B * s)) * s ^ (-(5 / 2) : ℝ))) := by
  have hl := (tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul 4
  rw [mul_zero] at hl
  have hu := (tendsto_exp_atTop.comp hx).eventually_ge_atTop (2 * s)
  refine ((hf.sub (ha.add (hb.mul_const s))).mul_const _).congr' ?_
  filter_upwards [hl.eventually (ge_mem_nhds hs), hu] with n hn hn'
  dsimp only [adjusted, dilate, regular]
  rw [w.on _ ((le_div_iff₀ (exp_pos _)).mpr hn), upper_one hn', one_mul, one_mul]

end Cutoff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
