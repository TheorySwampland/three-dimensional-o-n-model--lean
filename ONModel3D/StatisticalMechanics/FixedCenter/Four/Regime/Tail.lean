module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Limit

/-! Both the high-count remainder and the leaf remainder are bounded by the original tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem eventually_leaf :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (-(1 / (2 * Real.sqrt (b t)))) ≤ t := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero
    (by norm_num : (0:ℝ) < 0.00001)).eventually_const_le (by norm_num : (-1/2:ℝ) < 0)
  filter_upwards [self_mem_nhdsWithin, h] with t ht hl
  have ht' : 0 < t := ht
  have hb := b_pos ht'
  rw [← Real.le_log_iff_exp_le ht', ← neg_div, div_le_iff₀ (by positivity), sqrt_b ht']
  linarith only [hl]

theorem eventually_tail :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (-(L t * (1 / (2 * b t)) / 192)) ≤ t := by
  filter_upwards [self_mem_nhdsWithin, Outside.eventually_large 0,
    b_zero.eventually_le_const (by norm_num : (0:ℝ) < 0.00001 / 384)] with t ht hl hb
  have ht' : 0 < t := ht
  have hp := b_pos ht'
  have he : Real.log (2 / t) ≤ L t * (1 / (2 * b t)) / 192 := by
    rw [L, le_div_iff₀ (by norm_num : (0:ℝ) < 192), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb hl]
  refine (Real.exp_le_exp.mpr (neg_le_neg he)).trans ?_
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact half_le_self ht'.le

theorem eventually_hy :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * Real.sqrt (b t) < 1/4 := by
  have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul b_zero.sqrt
  rw [zero_mul] at h
  exact h.eventually_lt_const (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
