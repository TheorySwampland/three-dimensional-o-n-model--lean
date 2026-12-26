module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar power comparison for the two square-root estimates of
response/scale (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root

theorem scalar {C h M : ℝ} (hC : 0 < C) (hh : 0 < h) (hM : 0 ≤ M)
    (hs : 1/4 ≤ h * (C * M ^ (2/3 : ℝ))) :
    (1 / (4*C)) ^ (3/2 : ℝ) * h ^ (1/2 : ℝ) ≤ h^2 * M := by
  have ha : 1 / (4*C) ≤ h * M ^ (2/3 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  have hb := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow hh.le (by positivity), ← Real.rpow_mul hM,
    show (2/3 : ℝ) * (3/2) = 1 by norm_num, Real.rpow_one] at hb
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ h ^ (1/2 : ℝ))).trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_add hh, show (3/2 : ℝ) + 1/2 = 2 by norm_num, Real.rpow_two]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root
