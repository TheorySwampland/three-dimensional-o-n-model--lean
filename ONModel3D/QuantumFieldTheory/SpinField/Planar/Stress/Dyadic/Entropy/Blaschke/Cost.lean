module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of a cardinal function on a separated grid

Split the reciprocal differences at the designated node. Each half is
one term of the exponential series, so the product is bounded without
Stirling estimates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke

open Filter Metric
open scoped Topology

open Finset

private theorem factorial_cost {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    (∏ k ∈ range n, X / ((k : ℝ) + 1)) ≤ Real.exp X := by
  rw [prod_div_distrib, prod_const, card_range]
  have he : ∏ k ∈ range n, ((k : ℝ) + 1) = (n.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [he]
  exact Real.pow_div_factorial_le_exp X hX n

theorem cardinal_cost {X : ℝ} {N j : ℕ} (hX : 0 ≤ X) (hj : j < N)
    {g : ℕ → ℝ} (hn : ∀ k, 0 ≤ g k) (hs : g j = 1)
    (hg : ∀ k < N, j ≠ k → g k ≤ X / |(j : ℝ) - k|) :
    ∏ k ∈ range N, g k ≤ Real.exp (2 * X) := by
  have hl : ∏ k ∈ range j, g k ≤ Real.exp X := by
    rw [← prod_range_reflect]
    refine le_trans (prod_le_prod₀ (fun k _ => hn _) ?_) (factorial_cost hX j)
    intro k hk
    have hk' := mem_range.mp hk
    refine (hg (j - 1 - k) (by omega) (by omega)).trans_eq ?_
    have h : (j : ℝ) - ((j - 1 - k : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : k ≤ j - 1), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      ring
    rw [h, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
  have hr : ∏ k ∈ range (N - (j+1)), g (j+1+k) ≤ Real.exp X := by
    refine le_trans (prod_le_prod₀ (fun k _ => hn _) ?_) (factorial_cost hX _)
    intro k hk
    have hk' := mem_range.mp hk
    refine (hg (j+1+k) (by omega) (by omega)).trans_eq ?_
    have h : (j : ℝ) - ((j+1+k : ℕ) : ℝ) = -((k : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [h, abs_neg, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
  rw [← Nat.add_sub_of_le (show j + 1 ≤ N from hj), prod_range_add, prod_range_succ,
    hs, mul_one, two_mul, Real.exp_add]
  exact mul_le_mul hl hr (prod_nonneg fun _ _ => hn _) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke
end
