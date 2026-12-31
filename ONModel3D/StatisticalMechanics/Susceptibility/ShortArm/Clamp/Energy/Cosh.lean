module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! A uniform Lipschitz bound on the logarithm of the sign weight.
It applies before summing the contributions from all free exterior signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy

private theorem logcosh_le (x y : ℝ) : Real.log (Real.cosh x) - Real.log (Real.cosh y) ≤ |x-y| := by
  have he : Real.cosh x ≤ Real.exp |x-y| * Real.cosh y := by
    rw [Real.cosh_eq, Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr ?_)
      (Real.exp_le_exp.mpr ?_)) zero_le_two
    · exact sub_le_iff_le_add.mp (le_abs_self _)
    · linarith only [neg_le_abs (x-y)]
  have hh := Real.log_le_log (Real.cosh_pos _) he
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',Real.log_exp] at hh
  exact sub_le_iff_le_add.mpr hh

theorem logcosh (x y : ℝ) : |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨logcosh_le x y,(logcosh_le y x).trans_eq (abs_sub_comm y x)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy
end
