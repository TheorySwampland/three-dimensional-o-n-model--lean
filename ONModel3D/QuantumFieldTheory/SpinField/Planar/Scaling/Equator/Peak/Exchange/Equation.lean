module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrate the actual exchange equation on one chart and estimate
the seam between that chart and the next one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set MeasureTheory

/-- The negative time derivative V of the total profile H equals the
dilation term of P, the mixed response F, and a uniform lattice error.
Only values within the chart enter this assertion. -/
structure Equation (x C : ℝ) (H V P Q F : ℝ → ℝ → ℝ) : Prop where
  deep : 4 ≤ exp x
  constant : 0 ≤ C
  profile : Joint x H
  velocity : Joint x V
  mixed : Joint x F
  time : ∀ s ∈ band x, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => -H u s) (V t s) t
  curvature : ∀ t ∈ Ioc (0 : ℝ) 1, Smooth x (P t) (Q t)
  bound : ∀ t ∈ Ioc (0 : ℝ) 1, Controlled C x (P t)
  residual : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ band x,
    |V t s - F t s - dilation (P t) (Q t) s| ≤ C * exp (-(2 * x))

def price (w : Cutoff) (C : ℝ) : ℝ := cost w C + π ^ 2 * (w.bound.choose * C)

theorem price_nonneg (w : Cutoff) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ price w C :=
  add_nonneg (cost_nonneg w hC) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (zero_le_one.trans w.bound.choose_spec.1) hC))

variable {x C : ℝ} {H V P Q F : ℝ → ℝ → ℝ}

namespace Equation

theorem at_time (h : Equation x C H V P Q F) (w : Cutoff) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    |w.reading x (V t) - w.reading x (F t)| ≤ price w C * exp (-(x / 4)) := by
  have hv := h.velocity.section_curvature (Ioc_subset_Icc_self ht)
  have hf := h.mixed.section_curvature (Ioc_subset_Icc_self ht)
  have hc := h.curvature _ ht
  have hd := dilation_le w h.deep hc (h.bound _ ht)
  have he := reading_bound w w.bound.choose_spec.1 w.bound.choose_spec.2
    (mul_nonneg h.constant (exp_pos _).le)
    (f := fun s => V t s - F t s - dilation (P t) (Q t) s) (h.residual t ht)
  rw [reading_sub w (f := fun s => V t s - F t s) (hv.sub hf) hc.continuous, reading_sub w hv hf] at he
  have hx : 0 ≤ x := one_le_exp_iff.mp (by linarith only [h.deep])
  have he' : π ^ 2 * (w.bound.choose * (C * exp (-(2 * x)))) * exp (3 / 2 * x) ≤
      π ^ 2 * (w.bound.choose * C) * exp (-(x / 4)) := by
    rw [← mul_assoc w.bound.choose, ← mul_assoc (π ^ 2), mul_assoc _ (exp _),
      ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hx]))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans w.bound.choose_spec.1) h.constant))
  rw [price, add_mul]
  have hh := abs_add_le (w.reading x (dilation (P t) (Q t)))
    (w.reading x (V t) - w.reading x (F t) - w.reading x (dilation (P t) (Q t)))
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add hd (he.trans he'))

theorem integrated (h : Equation x C H V P Q F) (w : Cutoff) :
    |w.reading x (H 0) - w.reading x (H 1) - w.average x F| ≤ price w C * exp (-(x / 4)) := by
  rw [← reading_sub w (h.profile.section_curvature ⟨le_rfl, zero_le_one⟩)
      (h.profile.section_curvature ⟨zero_le_one, le_rfl⟩),
    ← h.velocity.endpoints w (fun _ => h.profile.section_time) h.time]
  unfold Cutoff.average
  rw [← integral_sub (h.velocity.integrable w) (h.mixed.integrable w), ← Real.norm_eq_abs]
  let B := price w C * exp (-(x / 4))
  have hb : IntegrableOn (fun _ : ℝ => B) (Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  have ht : (∫ _t in Ioc (0 : ℝ) 1, B) = B := by simp [Real.volume_real_Ioc]
  refine (norm_integral_le_of_norm_le hb ?_).trans_eq ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  rw [Real.norm_eq_abs]
  exact h.at_time w ht'

/-- The only contribution from changing charts is the mismatch of the
final reading on one chart and the initial reading on the next chart. -/
theorem step (h : Equation x C H V P Q F) (w : Cutoff) {y z D : ℝ}
    (hy : y = -w.reading x (H 0)) (hz : |z + w.reading x (H 1)| ≤ D) :
    |z - y - w.average x F| ≤ D + price w C * exp (-(x / 4)) := by
  have he : z - y - w.average x F = z + w.reading x (H 1) +
      (w.reading x (H 0) - w.reading x (H 1) - w.average x F) := by rw [hy]; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hz (h.integrated w))

end Equation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
