module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Sum the increments over consecutive layers, leaving a gap of n
layers for the delayed argument. Subtracting the constant error before
iterating keeps it from accumulating across the blocks. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration

open Filter Finset

variable {u : ℕ → ℝ} {n L b : ℕ} {K ε : ℝ}

private theorem block (hn : 0 < n) (hK : K ≤ (n:ℝ)^4) (hu : Monotone u)
    (h : ∀ r : ℕ, n ≤ r → r < L → u (r-n) ≤ K * (u (r+1) - u r) + ε)
    (hi : ε ≤ u b) (hb : b + (n + n^5) ≤ L) :
    n * (u b - ε) ≤ u (b + (n + n^5)) - ε := by
  let f (j : ℕ) := u (b+n+j)
  have hs : (∑ _j ∈ range (n^5), (u b - ε)) ≤
      ∑ j ∈ range (n^5), (n:ℝ)^4 * (f (j+1) - f j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have he := (hu (show b ≤ b+n+j-n by omega)).trans (h (b+n+j) (by omega) (by omega))
    refine (sub_le_iff_le_add.mpr he).trans ?_
    rw [show f (j+1) = u (b+n+j+1) by simp only [f, Nat.add_assoc]]
    exact mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (hu (Nat.le_succ _)))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, ← mul_sum, sum_range_sub f,
    pow_succ (n:ℝ) 4, mul_assoc] at hs
  have hr := le_of_mul_le_mul_left hs (by positivity)
  dsimp only [f, Nat.add_zero] at hr
  rw [← Nat.add_assoc]
  exact hr.trans (sub_le_sub le_rfl (hi.trans (hu (Nat.le_add_right _ _))))

theorem growth (hn : 0 < n) (hK : K ≤ (n:ℝ)^4) (hu : Monotone u)
    (h : ∀ r : ℕ, n ≤ r → r < L → u (r-n) ≤ K * (u (r+1) - u r) + ε)
    (he : 0 ≤ ε) (hi : ε + ε ≤ u b) (k : ℕ) (hb : b + k*(n + n^5) ≤ L) :
    (n:ℝ)^k * ε ≤ u (b + k*(n + n^5)) - ε := by
  induction k with
  | zero => simpa only [zero_mul, Nat.add_zero, pow_zero, one_mul] using le_sub_iff_add_le.mpr hi
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hb ⊢
    rw [pow_succ', mul_assoc]
    have hk := ih (by omega)
    have hl := (le_add_of_nonneg_right he).trans hi
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
      (block hn hK hu h (hl.trans (hu (Nat.le_add_right _ _))) hb)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration
