module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Statement

/-! The shell exponents of `response/entropy.md`. The choices
of growth and decay allow a fourfold step in the frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

/-- Power in the cost after summing from the chosen frequency to the ultraviolet. -/
def decay : ℝ := 6*alpha - 2

/-- Maximum admissible quadratic source on a shell of frequency p scales as p^growth. -/
def growth : ℝ := 3 - decay

/-- Homogeneous-field scale producing cost proportional to the effective dimension. -/
def scale (p : ℝ) := p ^ (3/r)

variable {p t : ℝ}

theorem decay_lower : -2 ≤ decay := by norm_num [decay, alpha, Q]
theorem decay_upper : decay ≤ -(1/2) := by norm_num [decay, alpha, Q]
theorem growth_lower : 1 ≤ growth := by norm_num [growth, decay, alpha, Q]

theorem scale_pos (hp : 0 < p) : 0 < scale p := Real.rpow_pos_of_pos hp _

theorem scale_cost (hp : 0 < p) : scale p ^ r = p ^ 3 := by
  rw [scale, ← Real.rpow_mul hp.le, div_mul_cancel₀ _ (by norm_num [r] : r ≠ 0)]
  norm_num

theorem scale_mass (hp : 0 < p) : scale p ^ (2-r) * p ^ 2 = p ^ growth := by
  rw [scale, ← Real.rpow_mul hp.le, ← Real.rpow_two, ← Real.rpow_add hp]
  norm_num [growth, decay, alpha, Q, r]

theorem shell_cost (hp : 0 < p) : p ^ growth * p ^ decay = p ^ 3 := by
  rw [← Real.rpow_add hp, growth, sub_add_cancel]
  norm_num

theorem decay_step (hp : 0 < p) : 2 * (4*p) ^ decay ≤ p ^ decay := by
  have h : (4:ℝ) ^ decay ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) decay_upper).trans_eq ?_
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show √(4:ℝ) = 2 by norm_num]
    norm_num
  rw [Real.mul_rpow (by norm_num) hp.le, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by linarith only [h])

theorem growth_step (hp : 0 < p) : 2 * p ^ growth ≤ (4*p) ^ growth := by
  rw [Real.mul_rpow (by norm_num) hp.le]
  exact mul_le_mul_of_nonneg_right
    ((by norm_num : (2:ℝ) ≤ 4).trans (Real.self_le_rpow_of_one_le (by norm_num) growth_lower))
    (by positivity)

theorem decay_base (hp : 1 ≤ p) : (p^2)⁻¹ ≤ p ^ decay := by
  have hh : 0 < p := zero_lt_one.trans_le hp
  rw [← Real.rpow_two, ← Real.rpow_neg hh.le]
  exact Real.rpow_le_rpow_of_exponent_le hp decay_lower

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
