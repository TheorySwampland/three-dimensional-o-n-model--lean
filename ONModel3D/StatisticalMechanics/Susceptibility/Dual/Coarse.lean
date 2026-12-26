module

public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Upper

/-! Uniform power bounds for all inverse scales. Losing one third of
a power for each pressure logarithm and one tenth for the energy
logarithm gives the same geometric ratio in the two dyadic series. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

open Pressure

variable {A C x : ℝ}

theorem denominator (hx : 1 ≤ x) :
    x ^ 3 * Real.log x ^ 2 ≤ 9 * x ^ (11 / 3 : ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hl := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/3)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx) hl 2)
    (pow_nonneg hp.le 3)).trans_eq ?_
  rw [div_pow, ← Real.rpow_mul_natCast hp.le, show (11 / 3 : ℝ) =
    (↑(3 : ℕ) : ℝ) + 1 / 3 * ↑(2 : ℕ) by norm_num, Real.rpow_add hp, Real.rpow_natCast]
  ring

theorem pressure_rate (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ → ℝ, Tile g C → ∀ r : ℝ, 1 ≤ r →
      c / r ^ (11 / 3 : ℝ) ≤ g r⁻¹ := by
  have hU := cutoff_gt hC
  have hu := zero_lt_one.trans hU
  have hc := coefficient_pos hC
  refine ⟨coefficient C / (9 * cutoff C ^ (11/3 : ℝ)), by positivity, fun g ht r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have hx := le_mul_of_one_le_right hu.le hr
  have hx' := hU.trans_le hx
  have hlog := Real.log_pos hx'
  have ht' := lower hC ht hx (μ := r⁻¹) (by
    rw [abs_of_pos (inv_pos.mpr hr')]
    exact (inv_le_inv₀ (mul_pos hu hr') hr').mpr (le_mul_of_one_le_left hr'.le hU.le))
  calc
    _ = coefficient C / (9 * (cutoff C * r) ^ (11 / 3 : ℝ)) := by
      rw [Real.mul_rpow hu.le hr'.le]
      ring
    _ ≤ coefficient C / ((cutoff C * r) ^ 3 * Real.log (cutoff C * r) ^ 2) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (denominator hx'.le)
    _ = coefficient C * ((cutoff C * r)⁻¹) ^ 3 / Real.log (cutoff C * r) ^ 2 := by
      rw [inv_pow]
      ring
    _ ≤ _ := ht'

theorem energy_rate (hA : 0 < A) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ g : ℝ → ℝ, Linear g 1 A → Tile g C → ∀ r : ℝ, 1 ≤ r →
      dual g r⁻¹ ≤ D / r ^ (7 / 5 : ℝ) := by
  have hu := zero_lt_one.trans (cutoff_gt hC)
  refine ⟨max (1280 * C) (A * cutoff C ^ (7/5 : ℝ)), by positivity, fun g ha ht r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  rcases le_total (cutoff C) r with hx | hx
  · refine (upper hC ht hx (v := r⁻¹) (abs_of_pos (inv_pos.mpr hr')).le).trans ?_
    have hl := Real.log_le_rpow_div hr'.le (by norm_num : (0 : ℝ) < 1/10)
    calc
      _ ≤ 128 * C * (r ^ (1/10 : ℝ) / (1/10)) / r ^ (3/2 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)
      _ = 1280 * C / r ^ (7/5 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 7 / 5 + 1 / 10 by norm_num, Real.rpow_add hr']
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (unit ha ((abs_of_pos (inv_pos.mpr hr')).le.trans (inv_le_one_of_one_le₀ hr))).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le hx (by norm_num)) hA.le).trans
      (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
