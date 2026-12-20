module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A cutoff for the scalar affinity estimate with full observation,
center-kernel/latent.md, lines 38–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

theorem cutoff {d A e T : ℝ} (hd : |d| ≤ 2) (ha : 0 ≤ A) (he : 0 ≤ e) (ht : 0 < T)
    (h : d^2 * Real.exp (-A) ≤ 2 * e) :
    d^2 ≤ 4 * A / T + 2 * Real.exp T * e := by
  rcases le_total T A with hT | hA
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hd' : d^2 ≤ 2^2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
    norm_num at hd'
    exact (le_div_iff₀ ht).mpr (mul_le_mul hd' hT ht.le (by norm_num))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    refine ((div_le_iff₀ (Real.exp_pos A)).mp h).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) (by norm_num)) he

theorem exp_half_log {L : ℝ} (hl : 0 < L) :
    Real.exp (Real.log (2*L) / 2) = Real.sqrt (2*L) := by
  rw [← Real.log_sqrt (by positivity : 0 ≤ 2*L), Real.exp_log (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
