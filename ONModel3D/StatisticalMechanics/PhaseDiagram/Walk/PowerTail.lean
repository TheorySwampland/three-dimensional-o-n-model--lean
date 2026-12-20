module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The power-law part of the return probability tail,
ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

private theorem power_step {x : ℝ} (hx : 1 < x) :
    0.242 / (x * Real.sqrt x) ≤ 0.484 / Real.sqrt (x-1) - 0.484 / Real.sqrt x := by
  have h0 : 0 < x := lt_trans zero_lt_one hx
  have h1 : 0 < x - 1 := sub_pos.mpr hx
  have h : Real.sqrt (x-1) * (1 + 2*x) ≤ 2*x * Real.sqrt x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h0.le]
    linarith only [h0]
  field_simp
  linarith only [h]

theorem power_tail (m : ℕ) :
    (∑ n ∈ Finset.Ico 401 m, (0.242 : ℝ) / ((n : ℝ) * Real.sqrt n)) ≤ 0.0242 := by
  by_cases hm : 401 ≤ m
  · let f (n : ℕ) := 0.484 / Real.sqrt ((n : ℝ) - 1)
    have hf : f 401 = 0.0242 := by
      have hs : Real.sqrt 400 = 20 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
      norm_num [f, hs]
    calc
      _ ≤ ∑ n ∈ Finset.Ico 401 m, (f n - f (n+1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h : 1 < n := lt_of_lt_of_le (by decide : 1 < 401) (Finset.mem_Ico.mp hn).1
        simpa only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          power_step (x := n) (by exact_mod_cast h)
      _ = f 401 - f m := by
        simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun n => -f n) hm
      _ ≤ _ := (sub_le_self _ (by unfold f; positivity)).trans_eq hf
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hm), Finset.sum_empty]
    norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
