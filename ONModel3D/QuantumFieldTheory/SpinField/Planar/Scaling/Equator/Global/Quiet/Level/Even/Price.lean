module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Difference
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two factorial denominators absorb both the number of pairings and the marked crossings. The resulting double sum factors into two exponential series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Finset

def price (A : ℝ) (n : ℕ) : ℝ := (4*A)^n / n.factorial

theorem price_nonneg {A : ℝ} (ha : 0 ≤ A) (n : ℕ) : 0 ≤ price A n := by
  unfold price
  positivity

theorem price_sum (A : ℝ) : HasSum (price A) (Real.exp (4*A)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private theorem factorial_sq (n : ℕ) :
    (n.factorial : ℝ)^2 ≤ (2*n).factorial := by
  rw [sq,two_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n n)

private theorem choices (n m : ℕ) : 1 + n * (m:ℝ) ≤ 2^(n+m) := by
  have h (k : ℕ) : (k:ℝ) + 1 ≤ 2^k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul (h n) (h m) (by positivity) (by positivity))
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]

private theorem pairings (n m : ℕ) :
    ((n+m).factorial : ℝ) ≤ 2^(n+m) * n.factorial * m.factorial := by
  have h := Nat.mul_le_mul_right m.factorial
    (Nat.mul_le_mul_right n.factorial (Nat.choose_le_two_pow (n+m) m))
  rw [Nat.add_choose_mul_factorial_mul_factorial] at h
  exact_mod_cast h

theorem cost_div {A : ℝ} (ha : 0 ≤ A) (n m : ℕ) :
    cost A n m / ((2*n).factorial * ((2*m).factorial:ℝ)) ≤ price A n * price A m := by
  have hn := Nat.factorial_pos n
  have hm := Nat.factorial_pos m
  have hn' := Nat.factorial_pos (2*n)
  have hm' := Nat.factorial_pos (2*m)
  rw [price,price,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold cost
  calc
    _ ≤ (2:ℝ)^(n+m) * (2^(n+m) * n.factorial * m.factorial) * A^(n+m) *
        (n.factorial * (m.factorial:ℝ)) := by
      gcongr
      · exact choices n m
      · exact pairings n m
    _ = (4*A)^n * (4*A)^m * ((n.factorial:ℝ)^2 * (m.factorial:ℝ)^2) := by
      rw [← pow_add,mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (factorial_sq n) (factorial_sq m) (by positivity) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
