module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Scalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The linear term of an even moment is kept separate. Every
higher binomial term then pays the square of the perturbation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open Finset

def tail (n : ℕ) : ℝ := ∑ k ∈ range (n-1), (Nat.choose n (k+2) : ℝ)

theorem tail_nonneg (n : ℕ) : 0 ≤ tail n :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

variable {n : ℕ}

private theorem split_sum (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+1), f k) = f 0 + f 1 + ∑ k ∈ range (n-1), f (k+2) := by
  rw [sum_range_succ',show n = n-1+1 by omega,sum_range_succ']
  simp only [Nat.zero_add,Nat.add_sub_cancel]
  ring

theorem power_step (hn : 0 < n) (he : Even n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (x y : ℝ) :
    |x + y| ^ n ≤ |x| ^ n + (n:ℝ) * (x ^ (n-1) * y) +
      tail n * a ^ 2 * (|x| ^ n + |y| ^ n / a ^ n) := by
  let m := max |x| (|y|/a)
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left ..)
  have hm' : m ^ n ≤ |x| ^ n + |y| ^ n / a ^ n := by
    rw [← div_pow]
    unfold m
    rcases le_total |x| (|y|/a) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hterm (k : ℕ) (hk : k ∈ range (n-1)) :
      y^(k+2) * x^(n-(k+2)) * (Nat.choose n (k+2) : ℝ) ≤
        (Nat.choose n (k+2) : ℝ) * a^2 * (|x|^n + |y|^n / a^n) := by
    have hh := mem_range.mp hk
    have hy : |y| ≤ a*m := (div_le_iff₀' ha).mp (le_max_right ..)
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg
      (Nat.cast_nonneg (Nat.choose n (k+2)) : (0:ℝ) ≤ _)]
    have hpow := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy (k+2))
      (pow_le_pow_left₀ (abs_nonneg x) (le_max_left |x| (|y|/a)) (n-(k+2)))
      (by positivity) (by positivity)
    rw [mul_pow,mul_assoc,← pow_add,show k+2+(n-(k+2)) = n by omega] at hpow
    have hv := hpow.trans (mul_le_mul (pow_le_pow_of_le_one ha.le hb (by omega : 2 ≤ k+2))
      hm' (by positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have ht := sum_le_sum hterm
  rw [← sum_mul,← sum_mul] at ht
  rw [he.pow_abs (x+y),add_comm x y,add_pow,split_sum hn]
  simp only [Nat.sub_zero,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one,
    Nat.choose_one_right,pow_one]
  refine add_le_add ?_ ht
  rw [he.pow_abs x]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
end
