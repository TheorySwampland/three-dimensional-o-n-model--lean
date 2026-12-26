module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Normal

/-! When a second count is at most one fourth of the first,
interchanging their roles favors the lifted terminal law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

theorem exp_le (hz : 256 ≤ z) {n m : Flow (Side E)} (hn : count S m ≤ count S n / 4) :
    Real.exp (count S m * (Real.log z + 2 * Real.log 4)) ≤
      Real.exp (count S n * (Real.log z - 2 * Real.log 4)) := by
  have hu : (4:ℝ)^4 ≤ z := by norm_num; exact hz
  have hl := Real.log_le_log (by norm_num) hu
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right hn (by linarith only [hl,h4])).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl,h4]) (count_nonneg _ _)

variable [Fintype E] (u v : E → V)

theorem swap_normal (h : Stretch S z k c k' c') (t : E → ℝ)
    {n m : Flow (Side E)} (hn : count S m ≤ count S n / 4) :
    Chain.normal u v k (step c) t n * Chain.normal u v k' (step c') t m ≤
      Chain.normal u v k (step c) t m * Chain.normal u v k' (step c') t n := by
  have hx := Chain.normal_nonneg u v h.hk (step_nonneg h.hc) t n
  have hy := Chain.normal_nonneg u v h.hk (step_nonneg h.hc) t m
  have hu := (normal_upper u v h t m).trans (mul_le_mul_of_nonneg_left (exp_le h.large hn) hy)
  refine (mul_le_mul_of_nonneg_left hu hx).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (normal_lower u v h t n) hy

variable [Fintype V]

theorem swap (h : Stretch S z k c k' c') (t : E → ℝ)
    {n m : Flow (Side E)} (hn : count S m ≤ count S n / 4) :
    Chain.law u v k (step c) t n * Chain.law u v k' (step c') t m ≤
      Chain.law u v k (step c) t m * Chain.law u v k' (step c') t n := by
  simp only [Chain.law, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (swap_normal u v h t hn)
    (mul_nonneg (Chain.partition_pos _ _ h.hk (step_nonneg h.hc) _).le
      (Chain.partition_pos _ _ h.hk' (step_nonneg h.hc') _).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
