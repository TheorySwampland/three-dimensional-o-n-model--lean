module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-sided multiplicative estimate and the marked error
combine with a single linear loss on each bounded interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

variable {L K X P M : ℝ}

theorem difference (hL : 0 ≤ L) (h : P ≤ Real.exp L * X) (h' : X ≤ Real.exp L * P) :
    |P-X| ≤ (Real.exp L - 1)*X := by
  have h₀ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hL)
  rcases le_total P X with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he h₀)
    rw [sub_mul,one_mul]
    exact sub_le_sub h' le_rfl
  rw [abs_of_nonneg (sub_nonneg.mpr he),sub_mul,one_mul]
  exact sub_le_sub h le_rfl

theorem add_word (hL : 0 ≤ L) (h : P ≤ Real.exp (10*L) * X)
    (h' : X ≤ Real.exp (10*L) * P) (hm : M ≤ (Real.exp L - 1) * P) :
    |P-X| + M ≤ (Real.exp (11*L) - 1) * X := by
  have h₀ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hL)
  refine (add_le_add (difference (by positivity) h h')
    (hm.trans (mul_le_mul_of_nonneg_left h h₀))).trans_eq ?_
  rw [show 11*L = L+10*L by ring,Real.exp_add]
  ring

theorem linear_cost (hL : 0 ≤ L) (hK : L ≤ K) :
    Real.exp (11*L) - 1 ≤ 11 * Real.exp (11*K) * L := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(11*L)))
    (Real.exp_pos (11*L)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 11))
  linarith only [hh,mul_le_mul_of_nonneg_right he hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
