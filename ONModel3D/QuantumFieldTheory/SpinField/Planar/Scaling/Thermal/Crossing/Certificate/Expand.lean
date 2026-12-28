module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Check
import Mathlib.Tactic.Ring

/-! Correctness of the homogeneous two-variable expansion. The second form
is the denominator on a bounded interval and the constant one on the last
energy segment. The same recurrence expands the two shifted spin powers. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

theorem weight_zero (A : Form) (i k n : ℕ) (hn : k < n) : weight A i k n = 0 := by
  induction k generalizing n with
  | zero => simp [weight, hn.ne']
  | succ k ih =>
    rw [weight, ih n (by omega), ih (n-1) (by omega)]
    simp

noncomputable def mon (k n : ℕ) (x y : ℝ) : ℝ := x ^ (k-n) * y ^ n

private theorem weight_step (A : Form) (i k : ℕ) (x y : ℝ) :
    (∑ n ∈ range (k+2), (weight A i (k+1) n : ℝ) * mon (k+1) n x y) =
    ((↑(if k < i then A.a else A.c) : ℝ) * x + (↑(if k < i then A.b else A.d) : ℝ) * y) *
      ∑ n ∈ range (k+1), (weight A i k n : ℝ) * mon k n x y := by
  let p := if k < i then A.a else A.c
  let q := if k < i then A.b else A.d
  let F (n : ℕ) := (p : ℝ) * weight A i k n * mon (k+1) n x y
  let G (n : ℕ) := (↑(if n = 0 then 0 else q * weight A i k (n-1)) : ℝ) * mon (k+1) n x y
  have he (n : ℕ) : (weight A i (k+1) n : ℝ) * mon (k+1) n x y = F n + G n := by
    simp only [weight, Nat.cast_add, Nat.cast_mul, add_mul, F, G, p, q]
  have hf : F (k+1) = 0 := by simp [F, weight_zero A i k (k+1) (by omega)]
  have hg : G 0 = 0 := by simp [G]
  simp only [he, sum_add_distrib]
  rw [sum_range_succ F, sum_range_succ' G, hf, hg, add_zero, add_zero,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hm : k+1-n = k-n+1 := by have := mem_range.mp hn; omega
  simp only [F, G, p, q, mon, hm, Nat.succ_sub_succ_eq_sub, Nat.succ_ne_zero,
    ite_false, Nat.sub_zero, Nat.cast_mul, pow_succ]
  ring

theorem weight_value (A : Form) (i k : ℕ) (x y : ℝ) :
    (∑ n ∈ range (k+1), (weight A i k n : ℝ) * mon k n x y) =
    ((A.a : ℝ) * x + A.b * y) ^ min k i * ((A.c : ℝ) * x + A.d * y) ^ (k-i) := by
  induction k with
  | zero => simp [mon, weight]
  | succ k ih =>
    rw [weight_step, ih]
    by_cases h : k < i
    · simp only [ite_eq_left h, min_eq_left h.le, min_eq_left (show k+1 ≤ i by omega),
        Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (show k+1 ≤ i by omega), pow_succ]
      ring
    · simp only [ite_eq_right h, min_eq_right (show i ≤ k by omega), min_eq_right (show i ≤ k+1 by omega),
        show k+1-i = k-i+1 by omega, pow_succ]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
