module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds for the lower and upper derivative terms of the moving
window. The lower estimate uses the full seven-quarter remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Filter Real Set MeasureTheory

def band (x : ℝ) : Set ℝ := Icc (exp (-x)) (exp x)

variable {x s a b C : ℝ} {f : ℝ → ℝ}

theorem gap (hx : 4 ≤ exp x) : 4 * exp (-x) ≤ 1 ∧ 1 ≤ exp x / 2 := by
  rw [exp_neg, ← div_eq_mul_inv]
  exact ⟨(div_le_one (exp_pos _)).mpr hx, by linarith only [hx]⟩

theorem ordered (hx : 4 ≤ exp x) : exp (-x) ≤ exp x := by
  linarith only [(gap hx).1, hx]

theorem left_band (w : Cutoff) (hx : 4 ≤ exp x) (hs : deriv (left w x) s ≠ 0) : s ∈ band x :=
  ⟨(left_deriv w hs).1, ((left_deriv w hs).2.trans (gap hx).1).trans (by linarith only [hx])⟩

theorem upper_band (hx : 4 ≤ exp x) (hs : deriv (upper x) s ≠ 0) : s ∈ band x :=
  ⟨by linarith only [(gap hx).1, (gap hx).2, (upper_deriv hs).1], (upper_deriv hs).2⟩

theorem low_power (hs : s ∈ Icc (exp (-x)) (4 * exp (-x))) :
    s ^ (1 / 4 : ℝ) ≤ 4 * exp (-(x / 4)) := by
  have hp := (exp_pos _).trans_le hs.1
  refine (Real.rpow_le_rpow hp.le hs.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  rw [Real.mul_rpow (by norm_num) (exp_pos _).le, ← Real.exp_mul,
    show -x * (1 / 4) = -(x / 4) by ring]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (exp_pos _).le

theorem high_power (hx : 4 ≤ exp x) (hs : exp x / 2 ≤ s) :
    s ^ (-(1 / 2) : ℝ) ≤ 2 * exp (-(x / 4)) := by
  refine (Real.rpow_le_rpow_of_nonpos (half_pos (exp_pos x)) hs
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans ?_
  rw [Real.div_rpow (exp_pos _).le two_pos.le, ← Real.exp_mul,
    Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
  have hx' : 0 ≤ x := Real.one_le_exp_iff.mp (by linarith only [hx])
  exact mul_le_mul (Real.rpow_le_self_of_one_le one_le_two (by norm_num))
    (Real.exp_le_exp.mpr (by linarith only [hx'])) (exp_pos _).le two_pos.le

private theorem edge_bound {u : ℝ → ℝ} {B : ℝ} (hu : IntegrableOn (deriv u) (Ioi 0))
    (hf : ∀ s, deriv u s ≠ 0 → |f s * s ^ (-(3 / 2) : ℝ)| ≤ B) :
    |∫ s in Ioi (0 : ℝ), edge u f s| ≤ variation u * B := by
  rw [variation, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hu.abs.mul_const B)
  filter_upwards with s
  rw [edge, Real.norm_eq_abs, abs_mul]
  by_cases hs : deriv u s = 0
  · rw [hs, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hf s hs) (abs_nonneg _)

theorem left_cost (w : Cutoff) (hx : 4 ≤ exp x) (h : Expansion C x f a b) :
    |∫ s in Ioi (0 : ℝ), edge (left w x) (fun t => f t - (a + b * t)) s| ≤
      variation w.w * (C * (4 * exp (-(x / 4)))) := by
  rw [← left_variation w x]
  apply edge_bound (integrable_left_deriv w x)
  intro s hs
  have hu := left_deriv w hs
  have hp := (exp_pos _).trans_le hu.1
  have hb := h.small _ ⟨hu.1, hu.2.trans (gap hx).1⟩
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hp _).le).trans ?_
  rw [mul_assoc, ← rpow_add hp, show 7 / 4 + -(3 / 2 : ℝ) = 1 / 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (low_power hu) h.nonneg

theorem upper_cost (hx : 4 ≤ exp x) (h : Expansion C x f a b) :
    |∫ s in Ioi (0 : ℝ), edge (upper x) f s| ≤
      variation (upper 0) * (C * (2 * exp (-(x / 4)))) := by
  rw [← upper_variation x]
  apply edge_bound (integrable_upper_deriv x)
  intro s hs
  have hu := upper_deriv hs
  have hp := (half_pos (exp_pos _)).trans_le hu.1
  have hb := h.large _ ⟨(gap hx).2.trans hu.1, hu.2⟩
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hp _).le).trans ?_
  rw [mul_assoc, mul_comm s, ← rpow_add_one hp.ne', show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  exact mul_le_mul_of_nonneg_left (high_power hx hu.1) h.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
