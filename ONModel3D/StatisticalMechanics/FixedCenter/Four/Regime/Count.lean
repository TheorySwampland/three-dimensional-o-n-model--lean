module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Power

/-! The count exponent grows slowly enough for a simultaneous tilt on all large-count terminals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem exp_mul (ht : 0 < t) :
    Real.exp (L t) * b t = 2 ^ (0.00001 : ℝ) * t ^ (0.00001 : ℝ) := by
  rw [L, mul_comm (0.00001 : ℝ), ← Real.rpow_def_of_pos (by positivity : 0 < 2 / t),
    Real.div_rpow zero_le_two ht.le, b, div_mul_eq_mul_div, mul_div_assoc,
    ← Real.rpow_sub ht]
  norm_num

theorem count_zero (β : ℝ) :
    Tendsto (fun t => 4 * C β t * Real.exp (L t) * b t) (𝓝[>] 0) (𝓝 0) := by
  have h := (center_zero β (by norm_num : (0:ℝ) < 0.00001)).const_mul
    (4 * 2 ^ (0.00001 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_assoc _ (Real.exp _), exp_mul ht]
  ring

theorem eventually_count (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 4 * C β t * Real.exp (L t) ≤ L t * (1 / (2 * b t)) / 192 := by
  filter_upwards [L_top.eventually_ge_atTop 1, self_mem_nhdsWithin,
    (count_zero β).eventually_le_const (by norm_num : (0:ℝ) < 1/384)] with t hL ht h
  have hb := b_pos (show 0 < t from ht)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 192), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [hL, h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
