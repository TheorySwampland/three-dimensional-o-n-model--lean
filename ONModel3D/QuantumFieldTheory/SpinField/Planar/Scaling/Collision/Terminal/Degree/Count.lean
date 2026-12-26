module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Definition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Count assignments by the total number j of positive legs in the
first copy. There are n(n−1) choices of the two distinguished positions.
The identities below clear that common denominator in degree.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Finset

/-- Number of ordered pairs of distinct positive legs out of k+2. -/
def choices (k : ℕ) : ℝ := ((k+2 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ)

/-- The binomial factors come from the two independently labelled signs. -/
def weight (b : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ)^2 * b j * b (n-j)

def sameCount (n j : ℕ) : ℝ :=
  (j : ℝ) * (j - 1 : ℝ) + (n - j : ℝ) * (n - j - 1 : ℝ)

def differentCount (n j : ℕ) : ℝ := 2 * (j : ℝ) * (n - j : ℝ)

private theorem both_first (k i : ℕ) :
    choices k * (k.choose i : ℝ) =
      ((k+2).choose (i+2) : ℝ) * ((i+2 : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ) := by
  unfold choices
  exact_mod_cast show (k+2) * (k+1) * k.choose i = (k+2).choose (i+2) * (i+2) * (i+1) by
    rw [Nat.mul_assoc, Nat.add_one_mul_choose_eq, ← Nat.mul_assoc, Nat.add_one_mul_choose_eq]

private theorem both_second (k i : ℕ) :
    choices k * (k.choose i : ℝ) =
      ((k+2).choose i : ℝ) * ((k+2-i : ℕ) : ℝ) * ((k+1-i : ℕ) : ℝ) := by
  unfold choices
  exact_mod_cast show (k+2) * (k+1) * k.choose i = (k+2).choose i * (k+2-i) * (k+1-i) by
    rw [Nat.mul_assoc, Nat.mul_comm (k+1), Nat.choose_mul_succ_eq,
      ← Nat.mul_assoc, Nat.mul_comm (k+2), Nat.choose_mul_succ_eq]

private theorem one_each (k i : ℕ) :
    choices k * (k.choose i : ℝ) =
      ((k+2).choose (i+1) : ℝ) * ((k+1-i : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ) := by
  unfold choices
  exact_mod_cast show (k+2) * (k+1) * k.choose i = (k+2).choose (i+1) * (k+1-i) * (i+1) by
    rw [Nat.mul_assoc, Nat.add_one_mul_choose_eq, ← Nat.mul_assoc, Nat.mul_comm (k+2),
      Nat.choose_mul_succ_eq, Nat.succ_sub_succ]

private theorem first_sum (b : ℕ → ℝ) (k : ℕ) :
    choices k * (∑ i ∈ range (k+1), (k.choose i : ℝ) * (k+2).choose (i+2) *
      b (i+2) * b (k-i)) =
        ∑ j ∈ range (k+2+1), weight b (k+2) j * ((j : ℝ) * (j - 1 : ℝ)) := by
  rw [sum_range_succ' _ (k+2), sum_range_succ' _ (k+1), mul_sum]
  simp only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, both_first]
  simp only [weight, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem second_sum (b : ℕ → ℝ) (k : ℕ) :
    choices k * (∑ i ∈ range (k+1), (k.choose i : ℝ) * (k+2).choose i * b i * b (k+2-i)) =
        ∑ j ∈ range (k+2+1), weight b (k+2) j *
          ((↑(k+2 : ℕ) - j : ℝ) * (↑(k+2 : ℕ) - j - 1 : ℝ)) := by
  rw [sum_range_succ _ (k+2), sum_range_succ _ (k+1), mul_sum]
  have h : (↑(k+2 : ℕ) - ↑(k+1 : ℕ) - 1 : ℝ) = 0 := by push_cast; ring
  simp only [h, sub_self, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, both_second,
    Nat.cast_sub (by omega : i ≤ k+2), Nat.cast_sub (by omega : i ≤ k+1)]
  simp only [weight, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem same_sum (b : ℕ → ℝ) (k : ℕ) :
    choices k * same b k = ∑ j ∈ range (k+2+1), weight b (k+2) j * sameCount (k+2) j := by
  rw [same, mul_add, first_sum, second_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

theorem different_sum (b : ℕ → ℝ) (k : ℕ) :
    choices k * different b k =
      ∑ j ∈ range (k+2+1), weight b (k+2) j * differentCount (k+2) j := by
  rw [different, mul_left_comm, mul_sum, mul_sum, sum_range_succ _ (k+2),
    sum_range_succ' _ (k+1)]
  simp only [differentCount, Nat.cast_zero, sub_self, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← mul_assoc (choices k), ← mul_assoc (choices k), ← mul_assoc (choices k), one_each,
    Nat.cast_sub (by omega : i ≤ k+1)]
  rw [weight, show k+2-(i+1) = k+1-i by omega]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
end
