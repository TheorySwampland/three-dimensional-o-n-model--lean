module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Scale

/-! Every fixed power of the logarithmic truncation is absorbed by an arbitrarily small power of the twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule

open Filter
open scoped Topology

variable {t : ℝ}

theorem pow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 ((0:ℝ)^a)) :=
    (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow ha.ne'] at h

theorem level_top : Tendsto (fun t => (level t:ℝ)) (𝓝[>] 0) atTop := by
  have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply tendsto_atTop_mono _ h
  intro t
  change -Real.log t ≤ _
  linarith only [level_ge t,neg_le_abs (Real.log t),abs_nonneg (Real.log t)]

theorem size_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => size t * t^a) (𝓝[>] 0) (𝓝 0) := by
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
  have ht := (hl.const_mul 4).add ((pow_zero ha).const_mul 3)
  simp only [abs_zero,mul_zero,add_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (size_pos t).le (Real.rpow_nonneg ht.out.le _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (0:ℝ) < t at ht
  have hs : size t ≤ 4 * |Real.log t| + 3 := by
    rw [size,level,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4 * |Real.log t| by positivity)]
  simp only [abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht a)]
  linarith only [mul_le_mul_of_nonneg_right hs (Real.rpow_pos_of_pos ht a).le]

theorem size_pow_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => size t ^ n * t^a) (𝓝[>] 0) (𝓝 0) := by
  by_cases hn : n = 0
  · simpa [hn] using pow_zero ha
  have hl := (size_zero (a := a/n) (by positivity)).pow n
  rw [zero_pow hn] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (0:ℝ) < t at ht
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,div_mul_cancel₀ _ (by exact_mod_cast hn : (n:ℝ) ≠ 0)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule
end
