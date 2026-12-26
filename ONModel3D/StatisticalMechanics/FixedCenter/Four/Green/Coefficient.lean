module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficients of the inverse square root expansion. The recurrence
makes the square of the series geometric, without any choice of matrix
square roots. See real-wick.md, passage back to the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n:ℝ) + 1/2) / (n+1) * coeff n

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  induction n with
  | zero => rw [coeff]; exact zero_le_one
  | succ n h => rw [coeff]; positivity

theorem coeff_le (n : ℕ) : coeff n ≤ 1 := by
  induction n with
  | zero => rw [coeff]
  | succ n h =>
    rw [coeff]
    exact (mul_le_of_le_one_left (coeff_nonneg _)
      ((div_le_one (by positivity)).mpr (by linarith))).trans h

theorem coeff_step (n : ℕ) :
    ((n+1:ℕ):ℝ) * coeff (n+1) = ((n:ℝ) + 1/2) * coeff n := by
  rw [Nat.cast_add, Nat.cast_one, coeff]
  field_simp

theorem convolution_step (n : ℕ) :
    ((n : ℝ)+1) * (∑ p ∈ antidiagonal (n+1), coeff p.1 * coeff p.2) =
      ((n : ℝ)+1) * (∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2) := by
  let f (p : ℕ × ℕ) := (p.1:ℝ) * coeff p.1 * coeff p.2
  let g (p : ℕ × ℕ) := coeff p.1 * ((p.2:ℝ) * coeff p.2)
  have hf : f (0,n+1) = 0 := by simp [f]
  have hg : g (n+1,0) = 0 := by simp [g]
  calc
    _ = ∑ p ∈ antidiagonal (n+1), (f p + g p) := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have he : (p.1:ℝ) + p.2 = (n:ℝ)+1 := by exact_mod_cast mem_antidiagonal.mp hp
      unfold f g
      rw [← he]
      ring
    _ = _ := by
      rw [sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ' (f := g),
        hf, hg, zero_add, zero_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have he : (p.1:ℝ) + p.2 = (n:ℝ) := by exact_mod_cast mem_antidiagonal.mp hp
      simp only [f, g, coeff_step]
      rw [← he]
      ring

theorem convolution (n : ℕ) : ∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2 = 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [convolution_step, ih]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
