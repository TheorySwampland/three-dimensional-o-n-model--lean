module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Definition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-! Exact propagation of the Legendre angular measure from spin `l`
to spin `l+1`. This avoids an extrapolation from finitely many spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset

theorem angular_add (l : ℕ) (f g : ℝ → ℝ) :
    angular l (fun m => f m + g m) = angular l f + angular l g := by
  simp only [angular, mul_add, sum_add_distrib]

theorem angular_mul (l : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    angular l (fun m => a * f m) = a * angular l f := by
  unfold angular
  rw [mul_left_comm a]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem angular_sum (l n : ℕ) (f : ℕ → ℝ → ℝ) :
    angular l (fun m => ∑ j ∈ range n, f j m) = ∑ j ∈ range n, angular l (f j) := by
  simp only [angular, mul_sum]
  rw [sum_comm]

private def mass (l i : ℕ) : ℝ := (i.centralBinom : ℝ) * ((l - i).centralBinom : ℝ)

private def offset (l i : ℕ) : ℝ := (l : ℝ) - 2 * i

private theorem central (i : ℕ) :
    ((i : ℝ) + 1) * ((i + 1).centralBinom : ℝ) = 2 * (2 * i + 1) * (i.centralBinom : ℝ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ i

private theorem left (l : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ range (l + 1 + 1), (i : ℝ) * mass (l + 1) i * f (offset (l + 1) i)) =
    ∑ i ∈ range (l + 1), 2 * mass l i * ((l : ℝ) + 1 - offset l i) * f (offset l i - 1) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have h : offset (l + 1) (i + 1) = offset l i - 1 := by
    simp only [offset, Nat.cast_add, Nat.cast_one]
    ring
  rw [h]
  simp only [mass, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, ← mul_assoc, central, offset]
  ring

private theorem right (l : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ range (l + 1 + 1),
      ((l : ℝ) + 1 - i) * mass (l + 1) i * f (offset (l + 1) i)) =
    ∑ i ∈ range (l + 1), 2 * mass l i * ((l : ℝ) + 1 + offset l i) * f (offset l i + 1) := by
  rw [sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : offset (l + 1) i = offset l i + 1 := by
    simp only [offset, Nat.cast_add, Nat.cast_one]
    ring
  have he : (l : ℝ) + 1 - i = ((l - i : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hi']; ring
  rw [h, he, mass, show l + 1 - i = l - i + 1 by omega, mul_left_comm, central,
    Nat.cast_sub hi', mass, offset]
  ring

/-- The two successors of the Fourier mode `m` are `m-1` and `m+1`.
The weights are exact, even for the two outermost modes. -/
theorem angular_step (l : ℕ) (f : ℝ → ℝ) :
    2 * ((l : ℝ) + 1) * angular (l + 1) f =
    angular l (fun m => ((l : ℝ) + 1 - m) * f (m - 1) +
      ((l : ℝ) + 1 + m) * f (m + 1)) := by
  have h : ((l : ℝ) + 1) *
      (∑ i ∈ range (l + 1 + 1), mass (l + 1) i * f (offset (l + 1) i)) =
      2 * ∑ i ∈ range (l + 1), mass l i *
        (((l : ℝ) + 1 - offset l i) * f (offset l i - 1) +
         ((l : ℝ) + 1 + offset l i) * f (offset l i + 1)) := by
    trans (∑ i ∈ range (l + 1 + 1), (i : ℝ) * mass (l + 1) i * f (offset (l + 1) i)) +
      ∑ i ∈ range (l + 1 + 1),
        ((l : ℝ) + 1 - i) * mass (l + 1) i * f (offset (l + 1) i)
    · rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    · rw [left, right, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
  unfold angular
  unfold mass offset at h
  rw [pow_succ, mul_inv_rev]
  linear_combination ((2 : ℝ)⁻¹ * (4 ^ l : ℝ)⁻¹) * h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
