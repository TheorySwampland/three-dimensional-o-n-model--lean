module

public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Definition

/-! Monotonicity turns the weighted axis bound into a pointwise bound
on the whole exterior. One factor of the squared tail then costs only
the total mass, as in disorder/slice.md following (7). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad)
open Finset

variable {G : Site → ℝ} {C s : ℝ} {n : ℕ}

theorem cube_le_sum (r : ℕ) :
    (1 + (r : ℝ)) ^ 3 ≤ 3 * ∑ i ∈ range (r + 1), (1 + (i : ℝ)) ^ 2 := by
  rw [mul_sum]
  have he := sum_range_sub (fun i => (i : ℝ) ^ 3) (r + 1)
  simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), sub_zero, Nat.cast_add,
    Nat.cast_one] at he
  rw [add_comm 1, ← he]
  exact sum_le_sum fun i _ => by nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem Input.axis_cube_le (h : Input G C s) (n : ℕ) :
    (1 + (n : ℝ)) ^ 3 * G (axis n) ≤ 3 * C * s := by
  refine (mul_le_mul_of_nonneg_right (cube_le_sum n) (h.nonneg _)).trans ?_
  rw [mul_assoc, sum_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i hi => ?_).trans (h.axis_sum n))
    (by norm_num)
  exact mul_le_mul_of_nonneg_left (h.antitone (Nat.le_of_lt_succ (mem_range.mp hi))) (sq_nonneg _)

theorem Input.tailSq_term_le (h : Input G C s) (n : ℕ) (x : Site) :
    (if n < rad x then G x ^ 2 else 0) ≤ G (axis n) * G x := by
  split
  · rename_i hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((h.le_axis x).trans (h.antitone hx.le)) (h.nonneg x)
  exact mul_nonneg (h.nonneg _) (h.nonneg _)

theorem Input.summable_tailSq (h : Input G C s) (n : ℕ) :
    Summable fun x => if n < rad x then G x ^ 2 else 0 :=
  Summable.of_nonneg_of_le (fun x => by split <;> positivity) (h.tailSq_term_le n)
    (h.summable.mul_left _)

theorem Input.tailSq_le (h : Input G C s) (hn : 1 ≤ n) :
    tailSq n G ≤ 3 * C * s ^ 2 / (n : ℝ) ^ 3 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (n : ℝ) ^ 3 * G (axis n) ≤ 3 * C * s :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le
      (le_add_of_nonneg_left zero_le_one) 3) (h.nonneg _)).trans (h.axis_cube_le n)
  unfold tailSq
  refine ((h.summable_tailSq n).tsum_le_tsum (h.tailSq_term_le n)
    (h.summable.mul_left _)).trans ?_
  rw [tsum_mul_left, h.mass, le_div_iff₀' (by positivity), ← mul_assoc, sq s, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha h.mass_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
