module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Limit

/-! Each fixed power of the center cutoff is absorbed by any positive power of the small parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}
variable {a : ℝ}

theorem log_zero (ha : 0 < a) : Tendsto (fun t => Real.log (2 / t) * t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Five.Schedule.pow_zero ha).const_mul (Real.log 2)).sub
    (tendsto_log_mul_rpow_nhdsGT_zero ha)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.log_div (by norm_num) (show 0 < t from ht).ne', sub_mul]

theorem center_zero (β : ℝ) (ha : 0 < a) :
    Tendsto (fun t => C β t * t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (log_zero ha).const_mul (Rare.D β + 1000)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (mul_nonneg (factor_pos β).le (Real.sqrt_nonneg _))
      (Real.rpow_pos_of_pos (show 0 < t from ht) _).le
  filter_upwards [self_mem_nhdsWithin, Outside.eventually_large 1] with t ht hl
  have hp := zero_le_one.trans hl
  have hs := (Real.sqrt_le_left hp).mpr (show Real.log (2 / t) ≤ Real.log (2 / t) ^ 2 by
    nlinarith only [hl])
  rw [C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
    (Real.rpow_pos_of_pos (show 0 < t from ht) _).le) (factor_pos β).le

theorem center_pow_zero (β : ℝ) (n : ℕ) (ha : 0 < a) :
    Tendsto (fun t => C β t ^ n * t ^ a) (𝓝[>] 0) (𝓝 0) := by
  by_cases hn : n = 0
  · simpa [hn] using Five.Schedule.pow_zero ha
  have h := (center_zero β (a := a/n) (by positivity)).pow n
  rw [zero_pow hn] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_pow, ← Real.rpow_mul_natCast (show 0 < t from ht).le,
    div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]

theorem R_zero (β : ℝ) : Tendsto (R β) (𝓝[>] 0) (𝓝 0) := by
  refine (center_zero β (by norm_num : (0:ℝ) < 0.00001)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [R, sqrt_b ht]

theorem center_b_zero (β : ℝ) (n : ℕ) :
    Tendsto (fun t => C β t ^ n * b t) (𝓝[>] 0) (𝓝 0) :=
  center_pow_zero β n (by norm_num : (0:ℝ) < 0.00002)

theorem center_R_zero (β : ℝ) (n : ℕ) :
    Tendsto (fun t => C β t ^ n * R β t) (𝓝[>] 0) (𝓝 0) := by
  refine (center_pow_zero β (n+1) (by norm_num : (0:ℝ) < 0.00001)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [R, sqrt_b ht, pow_succ, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
