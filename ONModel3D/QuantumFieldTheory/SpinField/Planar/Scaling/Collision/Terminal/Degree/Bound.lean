module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Count
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At total charge 2m, subtracting the two assignment counts leaves
a nonnegative multiple of (j−m)². The central summand is strictly
positive whenever the m-th collision coefficient is positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Finset

variable {b : ℕ → ℝ} {s : ℝ}

private theorem count_bound (r j : ℕ) :
    (r : ℝ) * differentCount (2*r+2) j ≤ ((r : ℝ)+1) * sameCount (2*r+2) j := by
  rw [← sub_nonneg]
  refine (mul_nonneg (by positivity : 0 ≤ 2 * (2 * (r : ℝ) + 1))
    (sq_nonneg ((j : ℝ) - (r+1 : ℝ)))).trans_eq ?_
  unfold differentCount sameCount
  push_cast
  ring

theorem balance (hb : ∀ i, 0 ≤ b i) (r : ℕ) :
    (r : ℝ) * different b (2*r) ≤ ((r : ℝ)+1) * same b (2*r) := by
  have hc : 0 < choices (2*r) := by unfold choices; positivity
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm, mul_left_comm (choices _), different_sum, same_sum, mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hw : 0 ≤ weight b (2*r+2) j :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hb _)) (hb _)
  rw [mul_left_comm, mul_left_comm ((r : ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (count_bound r j) hw

theorem different_pos (hb : ∀ i, 0 ≤ b i) {r : ℕ} (hr : 0 < b (r+1)) :
    0 < different b (2*r) := by
  refine mul_pos zero_lt_two (sum_pos' (fun i _ => ?_) ⟨r, mem_range.mpr (by omega), ?_⟩)
  · exact mul_nonneg (mul_nonneg (by positivity) (hb _)) (hb _)
  · rw [show 2*r+1-r = r+1 by omega]
    have h₁ := Nat.choose_pos (by omega : r ≤ 2*r)
    have h₂ := Nat.choose_pos (by omega : r+1 ≤ 2*r+2)
    positivity

theorem Comparison.bound (hc : Comparison b s) (hb : ∀ i, 0 ≤ b i) {m : ℕ}
    (hm : 0 < b m) : (m : ℝ) * (1 - s) ≤ 1 := by
  cases m with
  | zero => simp
  | succ r =>
    have h := (balance hb r).trans
      (mul_le_mul_of_nonneg_left (hc (2*r)) (by positivity))
    rw [← mul_assoc] at h
    have he := le_of_mul_le_mul_right h (different_pos hb hm)
    push_cast
    linarith only [he]

/-- Once one coefficient vanishes, the one-leg inequality forces every
higher coefficient to vanish as well. -/
theorem zero_tail (hb : ∀ i, 0 ≤ b i) (hstep : ∀ i, b (i+1) ≤ ((i+1 : ℕ) : ℝ) * b i)
    {i j : ℕ} (hi : b i = 0) (hij : i ≤ j) : b j = 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    exact le_antisymm ((hstep j).trans_eq (by rw [ih, mul_zero])) (hb _)

theorem degree_of_comparison (hb : ∀ i, 0 ≤ b i) (h₀ : b 0 = 1) (h₁ : b 1 = 1)
    (hstep : ∀ i, b (i+1) ≤ ((i+1 : ℕ) : ℝ) * b i)
    (hs : s < 1) (hc : Comparison b s) :
    ∃ d : ℕ, Degree b d ∧ (d : ℝ) * (1 - s) ≤ 1 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - s))
  let T := (range N).filter (fun i => 0 < b i)
  have hmem (i : ℕ) (hi : 0 < b i) : i ∈ T := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.cast_lt (α := ℝ) |>.mp ?_), hi⟩
    exact ((le_div_iff₀ (sub_pos.mpr hs)).mpr (hc.bound hb hi)).trans_lt hN
  have hone := hmem 1 (by rw [h₁]; exact zero_lt_one)
  have ht : T.Nonempty := ⟨1, hone⟩
  let d := T.max' ht
  have hd : 0 < b d := (mem_filter.mp (T.max'_mem ht)).2
  refine ⟨d, ⟨T.le_max' 1 hone, ?_, ?_⟩, hc.bound hb hd⟩
  · intro i hi
    by_cases hi₀ : i = 0
    · rw [hi₀, h₀]
      exact zero_lt_one
    exact (hb i).lt_of_ne fun hz => hd.ne' (zero_tail hb hstep hz.symm hi)
  · intro i hi
    exact le_antisymm (le_of_not_gt fun hp => hi.not_ge (T.le_max' i (hmem i hp))) (hb i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
