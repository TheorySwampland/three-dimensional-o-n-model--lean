module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Positive square-root calibration and relative error in the
inverse used to normalize a true sphere reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

variable {a b d u : ℝ}

/-- The calibrated unit a and the leading unit b. -/
structure Ratio (a b d : ℝ) : Prop where
  leading : 0 < b
  lower : b/2 ≤ a
  relative : |a/b - 1| ≤ d

theorem root (hb : 0 < b) (hd : d ≤ 1/2)
    (hu : |u/b^2 - 1| ≤ d) : Ratio (√u) b d := by
  have h₀ : 0 < u/b^2 := by linarith only [(abs_le.mp hu).1, hd]
  have ht : √u / b = √(u / b^2) := by
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hb.le]
  have he : |√u/b - 1| ≤ d := by
    rw [ht]
    have hp := Real.sqrt_nonneg (u/b^2)
    have h₁ : 1 ≤ |√(u/b^2)+1| := by linarith only [hp, le_abs_self (√(u/b^2)+1)]
    apply le_trans (le_mul_of_one_le_right (abs_nonneg _) h₁)
    rw [← abs_mul, mul_comm (_-1) (_+1), ← sq_sub_sq, Real.sq_sqrt h₀.le, one_pow]
    exact hu
  refine ⟨hb, ?_, he⟩
  have hh : 1/2 ≤ √u / b := by linarith only [(abs_le.mp he).1, hd]
  linarith only [(le_div_iff₀ hb).mp hh]

theorem Ratio.positive (h : Ratio a b d) : 0 < a :=
  (half_pos h.leading).trans_le h.lower

theorem Ratio.upper (h : Ratio a b d) : b/a ≤ 2 :=
  (div_le_iff₀ h.positive).mpr (by linarith only [h.lower])

theorem Ratio.inverse (h : Ratio a b d) : |b/a - 1| ≤ 2*d := by
  have ha := h.positive
  have hb := h.leading
  rw [show b/a-1 = (b/a)*(1-a/b) by field_simp,
    abs_mul, abs_of_pos (div_pos hb ha), abs_sub_comm 1]
  exact mul_le_mul h.upper h.relative (abs_nonneg _) (by norm_num)

theorem Ratio.exponential (h : Ratio a b d) {κ J : ℝ} (hb : 2 ≤ b * exp (κ*J)) :
    a⁻¹ ≤ exp (κ*J) := by
  apply (inv_le_iff_one_le_mul₀ h.positive).mpr
  linarith only [hb, mul_le_mul_of_nonneg_right h.lower (exp_pos (κ*J)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
