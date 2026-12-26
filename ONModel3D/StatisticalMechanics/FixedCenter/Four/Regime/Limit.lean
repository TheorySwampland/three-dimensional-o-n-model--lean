module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Definition

/-! The growing center radius and count exponent, and the vanishing time and their limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem factor_pos (β : ℝ) : 0 < Rare.D β + 1000 := by
  unfold Rare.D
  positivity

theorem log_top : Tendsto (fun t => Real.log (2 / t)) (𝓝[>] 0) atTop :=
  tendsto_atTop.2 Outside.eventually_large

theorem center_top (β : ℝ) : Tendsto (C β) (𝓝[>] 0) atTop :=
  (Real.tendsto_sqrt_atTop.comp log_top).const_mul_atTop (factor_pos β)

theorem L_top : Tendsto L (𝓝[>] 0) atTop :=
  log_top.const_mul_atTop (by norm_num : (0:ℝ) < 0.00001)

theorem ratio_zero (β : ℝ) : Tendsto (fun t => C β t / L t) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp log_top).const_div_atTop
    ((Rare.D β + 1000) / 0.00001)
  refine h.congr' ?_
  filter_upwards [Outside.eventually_large 1] with t ht
  have hl := zero_lt_one.trans_le ht
  have hs := Real.sqrt_pos.mpr hl
  dsimp only [Function.comp_apply, C, L]
  field_simp
  rw [Real.sq_sqrt hl.le]

theorem b_zero : Tendsto b (𝓝[>] 0) (𝓝 0) :=
  Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.00002)

theorem b_pos (ht : 0 < t) : 0 < b t := Real.rpow_pos_of_pos ht _

theorem sqrt_b (ht : 0 < t) : Real.sqrt (b t) = t ^ (0.00001 : ℝ) := by
  rw [b, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
