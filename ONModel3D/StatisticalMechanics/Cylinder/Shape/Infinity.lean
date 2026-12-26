module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Fade
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The comparison pressure and its derivative times the full scaled field window vanish at the upper endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem fade_limit : Tendsto fade atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1/2) (by norm_num)).comp
    Real.tendsto_sqrt_atTop
  unfold fade
  simpa only [Function.comp_def, Real.rpow_zero, one_mul] using h

theorem mul_fade_limit : Tendsto (fun t => t * fade t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2) (by norm_num)).comp
    Real.tendsto_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply, Real.rpow_two, Real.sq_sqrt ht, fade]

theorem thermal_limit (hr : 0 < r) : Tendsto (thermal r) atTop (𝓝 0) := by
  have h := fade_limit.const_mul (4 * amplitude)
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [sub_zero, Real.norm_eq_abs]
  exact thermal_bound hr ht

theorem slope_limit (hr : 0 < r) :
    Tendsto (fun t => t * slope r t) atTop (𝓝 0) := by
  have h := mul_fade_limit.const_mul (2 * r * amplitude)
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans_le ht), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (slope_bound hr ht) (zero_le_one.trans ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
