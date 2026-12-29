module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite averaging over shifted rows

Each side increments along a different diagonal of the grid.
Extend each shifted row of nonnegative increments before summing
the columns. The bottom increments telescope in each original row. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average

open Finset

variable {B D A : ℝ} {n : ℕ}

/-- Two adjacent increments leave only the two endpoints on each side. -/
theorem ends (F : ℕ → ℝ) (h : ∀ i ≤ n+1, ∀ j ≤ n+1, F i - F j ≤ B) :
    ∑ i ∈ range n, (F (i+2) - F i) ≤ 2*B := by
  have ht : ∑ i ∈ range n, (F (i+2) - F i) =
      F n - F 0 + (F (n+1) - F 1) := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      ring
  rw [ht,two_mul]
  exact add_le_add (h _ (by omega) _ (by omega)) (h _ (by omega) _ (by omega))

private theorem slide (F : ℕ → ℕ → ℝ) (s : ℕ → ℕ)
    (hs : ∀ i < n, s i ≤ n)
    (hp : ∀ i < n, ∀ j < n+n, 0 ≤ F i j)
    (h : ∀ j < n+n, ∑ i ∈ range n, F i j ≤ 2*B) :
    ∑ i ∈ range n, ∑ j ∈ range n, F i (s i+j) ≤ (n:ℝ)*(4*B) := by
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range (n+n), F i j := by
      refine sum_le_sum fun i hi => ?_
      have hi' := hs i (mem_range.mp hi)
      have h₁ : 0 ≤ ∑ j ∈ range (s i), F i j :=
        sum_nonneg fun j hj => hp i (mem_range.mp hi) j (by have := mem_range.mp hj; omega)
      have h₂ : ∑ j ∈ range (s i+n), F i j ≤ ∑ j ∈ range (n+n), F i j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hi' n))
          fun j hj _ => hp i (mem_range.mp hi) j (mem_range.mp hj)
      rw [sum_range_add] at h₂
      exact (le_add_of_nonneg_left h₁).trans h₂
    _ ≤ ∑ _j ∈ range (n+n), 2*B := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add]; ring

theorem grid (hn : 0 < n) (F G W : ℕ → ℕ → ℝ)
    (hp : ∀ i < n, ∀ j < n+n, 0 ≤ F i j)
    (hp' : ∀ i < n, ∀ j < n+n, 0 ≤ G i j)
    (hf : ∀ j < n+n, ∑ i ∈ range n, F i j ≤ 2*B)
    (hg : ∀ j < n+n, ∑ i ∈ range n, G i j ≤ 2*B)
    (hw : ∀ i < n, ∑ j ∈ range n, W i j ≤ 2*B)
    (h : ∀ i < n, ∀ j < n,
      D ≤ A + F i (n-i+j) + G i (i+j) + W i j) :
    (n:ℝ)*(D-A) ≤ 10*B := by
  have hf' := slide F (fun i => n-i) (fun _ _ => Nat.sub_le ..) hp hf
  have hg' := slide G (fun i => i) (fun _ hi => hi.le) hp' hg
  have hw' := sum_le_sum (s := range n) (fun i hi => hw i (mem_range.mp hi))
  have hl := sum_le_sum (s := range n) (fun i hi =>
    sum_le_sum (s := range n) (fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hl hw'
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hl,hf',hg',hw']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average
end
