module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The elementary lower bound of the factorial used for all degree costs. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table

theorem pow_le_factorial (l : ℕ) : (l:ℝ) ^ l ≤ 3 ^ l * (l.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (l:ℝ) (Nat.cast_nonneg l) l
  have f0 : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [div_le_iff₀ f0] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ f0.le)
  rw [← mul_one (l:ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le l

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table
