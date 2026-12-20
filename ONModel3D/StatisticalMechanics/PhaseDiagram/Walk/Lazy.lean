module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Binomial weights for the lazy walk, cf. ising-ii/random.md, lines 116–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem lazy_weight (n m : ℕ) :
    (∑ j ∈ Finset.range n, (j.choose m : ℝ) / 2^j) ≤ 2 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, div_mul_eq_div_div, ← Finset.sum_div, pow_zero, div_one]
    cases m with
    | zero =>
      specialize ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at ih ⊢
      linarith
    | succ m =>
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_div, Finset.sum_add_distrib,
        Nat.choose_zero_succ, Nat.cast_zero]
      linarith [ih m, ih (m+1)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
