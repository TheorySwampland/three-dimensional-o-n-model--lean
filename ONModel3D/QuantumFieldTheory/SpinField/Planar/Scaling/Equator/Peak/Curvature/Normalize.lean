module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Transfer
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Normalize a raw two-ended estimate by the squared amplitude.
The residual is allowed to be independent of the amplitude. The two
cutoffs retain precisely enough room to absorb this residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory Function
open scoped Topology

/-- At the small end the remainder is of order seven quarters. At the
large end it costs at most a square root. The error `e` is additive. -/
structure Raw (C x z e : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  small : ∃ a b : ℝ, |a| ≤ C ∧ |b| ≤ C ∧ ∀ s ∈ Icc (exp (-x)) 1,
    |f s - z * (a + b * s)| ≤ C * (z * s ^ (7 / 4 : ℝ) + e)
  large : ∀ s ∈ Icc 1 (exp x), |f s| ≤ C * (z * s ^ (1 / 2 : ℝ) + e)

variable {C x z e : ℝ} {f : ℝ → ℝ}

theorem Raw.controlled (h : Raw C x z e f) (hx : 2 ≤ exp x)
    (hz : 0 < z) (he : e / z ≤ exp (-(2 * x))) :
    Controlled (2 * C) x (fun s => f s / z) := by
  obtain ⟨a, b, ha, hb, hs⟩ := h.small
  have hC := (abs_nonneg _).trans ha
  have ht : C ≤ 2 * C := by linarith only [hC]
  have he' : e ≤ z * exp (-(2 * x)) := (div_le_iff₀' hz).mp he
  refine ⟨a, b, h.measurable.div_const _, hx, ha.trans ht, hb.trans ht, ?_, ?_⟩
  · intro s hmem
    have hp := (exp_pos _).trans_le hmem.1
    have hle : exp (-(2 * x)) ≤ s ^ (7 / 4 : ℝ) := by
      have hc := Real.rpow_le_rpow_of_exponent_ge hp hmem.2 (show (7 / 4 : ℝ) ≤ 2 by norm_num)
      rw [Real.rpow_two] at hc
      rw [two_mul, neg_add, exp_add, ← sq]
      exact (pow_le_pow_left₀ (exp_pos _).le hmem.1 2).trans hc
    rw [div_sub' hz.ne', abs_div, abs_of_pos hz, div_le_iff₀ hz]
    have hres := he'.trans (mul_le_mul_of_nonneg_left hle hz.le)
    exact (hs _ hmem).trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hres) hC).trans_eq (by ring))
  · intro s hmem
    have hpos : 0 ≤ x := Real.one_le_exp_iff.mp (one_le_two.trans hx)
    have hle := (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg two_pos.le hpos))).trans hmem.1
    have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hmem.1
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)) hz.le
    have h₂ := he'.trans (mul_le_mul_of_nonneg_left hle hz.le)
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact (h.large _ hmem).trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans_eq
      (by ring))

namespace Cutoff

def average (w : Cutoff) (x : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, w.reading x (F t)

theorem reading_div (w : Cutoff) (x z : ℝ) (f : ℝ → ℝ) :
    w.reading x (fun s => f s / z) = w.reading x f / z := by
  unfold reading
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
  rw [integral_div, mul_div_assoc]

theorem average_div (w : Cutoff) (x z : ℝ) (F : ℝ → ℝ → ℝ) :
    w.average x (fun t s => F t s / z) = w.average x F / z := by
  unfold average
  simp_rw [reading_div]
  rw [integral_div]

theorem measurable_reading (w : Cutoff) (x : ℝ) {F : ℝ → ℝ → ℝ}
    (h : Measurable (uncurry F)) : Measurable (fun t => w.reading x (F t)) := by
  have hl : Continuous (dilate (exp (-x)) w.w) :=
    w.smooth.continuous.comp (continuous_id.div_const _)
  have hu : Continuous (upper x) :=
    smoothTransition.continuous.comp (continuous_const.mul
      (continuous_const.sub (continuous_id.div_const _)))
  have hm := (hl.measurable.comp measurable_snd).mul (((hu.measurable.comp
    measurable_snd).mul h).mul (measurable_snd.pow_const (-(5 / 2) : ℝ)))
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

end Cutoff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
