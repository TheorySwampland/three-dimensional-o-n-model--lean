module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the prediction bounds over consecutive layers. The score
increments telescope, center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

theorem sum_estimate {a b : ℕ} (hab : a ≤ b) {δ β T d : ℝ} (hb : 0 < β) (ht : 0 < T)
    (s c : ℕ → ℝ) (hs : 0 ≤ s a) (hu : s b ≤ 2) (hc : (∑ j ∈ Finset.Ico a b, c j) ≤ 2*d)
    (h : ∀ j ∈ Finset.Ico a b, 4*δ^4 ≤ 2*β*c j/T + 2*Real.exp T * (s (j+1) - s j)) :
    4 * δ^4 * ((b-a:ℕ):ℝ) ≤ (4 * β * d) / T + 4 * Real.exp T := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm _ (4 * δ^4),
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_Ico_sub s hab] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · apply div_le_div_of_nonneg_right _ ht.le
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*β)).trans_eq (by ring)
  · have he : s b - s a ≤ 2 := (sub_le_self _ hs).trans hu
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*Real.exp T)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
