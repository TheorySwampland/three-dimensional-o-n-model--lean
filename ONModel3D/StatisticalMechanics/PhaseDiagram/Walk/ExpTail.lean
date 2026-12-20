module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.NormNum

/-! The geometric part of the return probability tail,
ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem exp_tail (m : ℕ) :
    (∑ n ∈ Finset.Ico 401 m, 2 * Real.exp (-(47 : ℝ) / 576 * n)) ≤ 0.000001 := by
  have h0 : (0 : ℝ) ≤ 0.93 := by norm_num
  have h1 : (0.93 : ℝ) < 1 := by norm_num
  have he : Real.exp (-(47 : ℝ) / 576) ≤ 0.93 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 47/576+1)
      (Real.add_one_le_exp (47/576)) |>.trans (by norm_num) : 1 / Real.exp (47/576) ≤ 0.93)
      |>.trans_eq rfl
  have hp : (0.93 : ℝ)^401 ≤ (1/4 : ℝ)^20 := by
    refine (pow_le_pow_of_le_one h0 h1.le (by decide : 20*20 ≤ 401)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 _) (by norm_num) _
  rw [← Finset.mul_sum]
  calc
    _ ≤ 2 * ∑ n ∈ Finset.Ico 401 m, (0.93 : ℝ)^n := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by norm_num)
      rw [Real.exp_mul_natCast]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ 2 * ((1/4 : ℝ)^20 / (1 - 0.93)) :=
      mul_le_mul_of_nonneg_left ((geom_sum_Ico_le_of_lt_one h0 h1).trans
        (div_le_div_of_nonneg_right hp (sub_pos.mpr h1).le)) (by norm_num)
    _ ≤ _ := by norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
