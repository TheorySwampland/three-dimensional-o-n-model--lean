module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Budget
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The integration constant in `heated/local.md` (7). Each path starts
at the same local configuration and ends at one of the contracted words.
The coefficients applied to the two endpoint columns must be identical. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set Finset

/-- A simultaneous estimate for the local expectation `U` and the
normalized covariance `V` as their insertion points move along a segment.
The parameter `D` covers the denominator cost as well as the signed windows. -/
structure Motion (U V : ℝ → ℝ) (D H : ℝ) : Prop where
  lower : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ D * U x ^ 2
  gradient : ∀ x ∈ Icc (0 : ℝ) 1, ∃ u v,
    HasDerivWithinAt U u (Icc 0 1) x ∧ HasDerivWithinAt V v (Icc 0 1) x ∧
      |v * U x - V x * u| ≤ D * H

namespace Motion

variable {U V : ℝ → ℝ} {D H : ℝ}

theorem ne (h : Motion U V D H) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : U x ≠ 0 := by
  intro hz
  have hf := h.lower x hx
  norm_num [hz] at hf

/-- Integration uses only a polynomial lower bound along the segment.
No estimate on a path extending all the way to a collision is needed. -/
theorem variation (h : Motion U V D H) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    |V 1 / U 1 - V 0 / U 0| ≤ D ^ 2 * H := by
  choose! u v hu hv hg using h.gradient
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun z => V z / U z)
        ((v x * U x - V x * u x) / U x ^ 2) (Icc 0 1) x :=
    (hv x hx).fun_div (hu x hx) (h.ne x hx)
  have hb (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      ‖(v x * U x - V x * u x) / U x ^ 2‖ ≤ D ^ 2 * H := by
    have hx' := Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_ne_zero (h.ne x hx'))]
    refine (hg x hx').trans ((le_mul_of_one_le_right (mul_nonneg hD hH)
      (h.lower x hx')).trans_eq ?_)
    ring
  simpa only [Real.norm_eq_abs, sub_zero, mul_one] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.mpr zero_le_one)

end Motion

/-- The endpoint sums for the same finite polynomial. The factors
`r_j ^ (m * Δ)` are included in `a j`. The mass bound comes from the
critical word. The covariance column has no constant term. -/
structure Elimination (m : ℕ) (a : Fin m → ℝ) (U V : Fin m → ℝ → ℝ)
    (q D H E : ℝ) : Prop where
  start : ∀ j, V j 0 / U j 0 = q
  path : ∀ j, Motion (U j) (V j) D H
  mass : 1 ≤ D * |∑ j, a j * U j 1|
  cost : ∑ j, |a j * U j 1| ≤ D
  cancel : |∑ j, a j * V j 1| ≤ E

variable {m : ℕ} {a : Fin m → ℝ} {U V : Fin m → ℝ → ℝ} {q D H E v : ℝ}

/-- Fix the integration constant by replacing every endpoint ratio
by its initial value in the covariance column. -/
theorem Elimination.quotient (h : Elimination m a U V q D H E)
    (hD : 0 ≤ D) (hH : 0 ≤ H) :
    |q| ≤ D * (E + D * (D ^ 2 * H)) := by
  have hj (j : Fin m) :
      |a j * V j 1 - a j * U j 1 * q| ≤ |a j * U j 1| * (D ^ 2 * H) := by
    have hd := (h.path j).variation hD hH
    rw [h.start] at hd
    have hn := (h.path j).ne 1 (right_mem_Icc.mpr zero_le_one)
    rw [show a j * V j 1 - a j * U j 1 * q =
      a j * U j 1 * (V j 1 / U j 1 - q) by field_simp, abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hsum : |(∑ j, a j * V j 1) - (∑ j, a j * U j 1) * q| ≤ D * (D ^ 2 * H) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hj j).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right h.cost (by positivity)
  have hprod : |(∑ j, a j * U j 1) * q| ≤ E + D * (D ^ 2 * H) := by
    have ht := norm_le_norm_add_norm_sub (∑ j, a j * V j 1) ((∑ j, a j * U j 1) * q)
    simp only [Real.norm_eq_abs] at ht
    exact ht.trans (add_le_add h.cancel hsum)
  refine (le_mul_of_one_le_left (abs_nonneg q) h.mass).trans ?_
  rw [mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_left hprod hD

/-- Reduction to the signed linear test, with fixed polynomial costs.
The term `E` also covers the remainder in the expansion of close clusters. -/
theorem Elimination.local_bound (h : Elimination m a U V q D H E)
    (hD : 1 ≤ D) (hE : E ≤ H) (hH : 0 ≤ H) (hv : |v| ≤ D * |q| + E) :
    |v| ≤ 3 * D ^ 5 * H := by
  have hD₀ := zero_le_one.trans hD
  have he : E ≤ D ^ 5 * H := hE.trans (le_mul_of_one_le_left hH (one_le_pow₀ hD))
  have hd : D ^ 2 * E ≤ D ^ 5 * H :=
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ D ^ 2)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by decide)) hH)
  have hq := mul_le_mul_of_nonneg_left (h.quotient hD₀ hH) hD₀
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
