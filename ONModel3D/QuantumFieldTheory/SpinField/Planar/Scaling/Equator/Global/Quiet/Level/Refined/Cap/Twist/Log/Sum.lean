module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fee
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Polynomial losses in angular depth are harmless in the two
relevant limits. Below unit layer weight the total tends to zero.
At the threshold it grows more slowly than the square-root scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Finset Filter Real
open scoped Topology

variable {p q C : ℝ}

theorem fee_small (m : ℕ) (hp : p ∈ Set.Ico (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n : ℕ => (n:ℝ)^m * fee p q n) atTop (𝓝 0) := by
  let r := max p q
  have hr : 0 ≤ r := hp.1.trans (le_max_left _ _)
  have ht : r < 1 := max_lt hp.2 hq.2
  have ha := tendsto_pow_const_mul_const_pow_of_lt_one m hr ht
  have hb := tendsto_pow_const_mul_const_pow_of_lt_one (m+1) hr ht
  have hh := ha.add (hb.add ha)
  rw [zero_add,zero_add] at hh
  apply squeeze_zero _ _ hh
  · intro n
    exact mul_nonneg (by positivity) (add_nonneg (pow_nonneg hp.1 _)
      (sum_nonneg fun i _ => mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg hq.1 _)))
  intro n
  have he : ∑ _i ∈ range (n+1), r^n = (n:ℝ)*r^n + r^n := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  have hv : fee p q n ≤ r^n + ((n:ℝ)*r^n + r^n) := by
    rw [← he]
    refine add_le_add (pow_le_pow_left₀ hp.1 (le_max_left p q) n) (sum_le_sum ?_)
    intro j hj
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (mul_le_mul (pow_le_pow_left₀ hp.1 (le_max_left p q) j)
      (pow_le_pow_left₀ hq.1 (le_max_right p q) (n-j)) (pow_nonneg hq.1 _)
      (pow_nonneg hr _)).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hl])
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (Nat.cast_nonneg n) m)).trans_eq (by ring)

theorem slower (m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^m ≤ √((2:ℝ)^n) := by
  have hr : 0 < √(2:ℝ) := by positivity
  have he : (√(2:ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀
    Real.one_lt_sqrt_two
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one m (inv_pos.mpr hr).le he).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with n hn
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos hr _),one_mul] at hn
  rw [show (2:ℝ)^n = (√(2:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt zero_le_two],
    Real.sqrt_sq (pow_nonneg hr.le _)]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
