module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Integer
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! The finite contribution to the return sum in ising-ii/random.md,
lines 126–141. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem running_real (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (count j : ℝ) / 36^j) = ((running n).2 : ℝ) / 36^n := by
  induction n with
  | zero => simp [count, term, running]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, running_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, add_div, pow_succ', mul_div_mul_left _ _ (by norm_num : (36 : ℝ) ≠ 0)]

private theorem scaled_lt {a n : ℕ} (h : 100000 * a < 149308 * 36^n) :
    (a : ℝ) / 36^n < 1.49308 := by
  rw [show (1.49308 : ℝ) = 149308 / 100000 by norm_num,
    div_lt_div_iff₀ (pow_pos (by norm_num) _) (by norm_num), mul_comm]
  exact_mod_cast h

theorem head_bound : (∑ j ∈ Finset.range 401, (count j : ℝ) / 36^j) < 1.49308 := by
  rw [running_real 400]
  exact scaled_lt running_bound

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
