module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Rate
import Mathlib.Tactic.Positivity

/-! Power comparisons at the square-root cutoff and the selected slope
penalty. All exponents are kept as exact rationals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

variable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
include ht ht'

theorem penalty_le :
    (t ^ (-0.04745 : ℝ)) ^ (1 - 1.9999 : ℝ) ≤ 1 := by
  rw [Heat.penalty_eq ht]
  exact Real.rpow_le_one ht.le ht' (by norm_num)

theorem main_power :
    (t ^ (-0.04745 : ℝ)) ^ (1 - 1.9999 : ℝ) * t ^ (0.3527 : ℝ) ≤ t ^ (0.40014 : ℝ) := by
  rw [Heat.penalty_eq ht, Heat.penalty_slope_eq ht]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem small_power : √t ≤ t ^ (0.40014 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem tail_power : t ^ 2 ≤ t ^ (0.40014 : ℝ) := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem weighted_power : (√t) ^ (-(1.9999:ℝ)) * t ^ 2 ≤ t ^ (0.40014 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_two, ← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
