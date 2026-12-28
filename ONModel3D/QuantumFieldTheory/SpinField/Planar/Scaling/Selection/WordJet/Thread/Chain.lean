module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A path of successive sparse record extensions. A step has a full
prefix, its local part and the local part with the new record. The
multiplicative separation identity is used before any formal division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset

/-- At step i the three rows represent BV, UB and B respectively.
The full row at i+1 represents UBV. -/
structure Chain (R : Type*) where
  full : ℕ → R
  added : ℕ → R
  near : ℕ → R

namespace Chain

variable {R : Type*} [CommRing R] (v : Chain R) (N : RingSeminorm R) (n : ℕ)

def defect (i : ℕ) : R := v.full (i+1) * v.near i - v.full i * v.added i

/-- Total movement of the two local records away from one. -/
def drift : ℝ := ∑ i ∈ range n, (N (v.added i - 1) + N (v.near i - 1))

def loss : ℝ := ∑ i ∈ range n, N (v.defect i)

theorem loss_nonneg : 0 ≤ v.loss N n := sum_nonneg fun _ _ => apply_nonneg _ _

theorem increment (i : ℕ) :
    v.full (i+1) - v.full i =
      v.defect i + v.full i * (v.added i - 1) - v.full (i+1) * (v.near i - 1) := by
  unfold defect
  ring

theorem increment_bound {M : ℝ} {i : ℕ}
    (h : N (v.full i) ≤ M) (h' : N (v.full (i+1)) ≤ M) :
    N (v.full (i+1) - v.full i) ≤
      N (v.defect i) + M * (N (v.added i - 1) + N (v.near i - 1)) := by
  rw [increment, mul_add, ← add_assoc]
  refine (map_sub_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add le_rfl ?_)) ?_)
  · exact (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_right h (apply_nonneg _ _))
  · exact (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_right h' (apply_nonneg _ _))

/-- A maximum over actual prefixes absorbs both the current and next
prefix in the implicit recurrence. No product of inverse marginals is
taken over the length of the path. -/
theorem bound (h : v.drift N n ≤ 1/2) {j : ℕ} (hj : j ≤ n) :
    N (v.full j) ≤ 2 * (N (v.full 0) + v.loss N n) := by
  obtain ⟨i, hi, hm⟩ := exists_max_image (range (n+1)) (fun j => N (v.full j))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  let M := N (v.full i)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hb : N (v.full i - v.full 0) ≤ v.loss N n + M * v.drift N n := by
    rw [← sum_range_sub v.full i, loss, drift, mul_sum, ← sum_add_distrib]
    refine (map_sum_le_sum _ _ _).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hi') ?_)
    · refine sum_le_sum fun k hk => v.increment_bound N (hm _ ?_) (hm _ ?_)
      · exact mem_range.mpr (by have := mem_range.mp hk; omega)
      · exact mem_range.mpr (by have := mem_range.mp hk; omega)
    · exact fun _ _ _ => add_nonneg (apply_nonneg _ _) (mul_nonneg hM
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have h₁ : M ≤ v.loss N n + M * (1/2) + N (v.full 0) :=
    (sub_add_bound N _ _).trans (add_le_add
      (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hM))) le_rfl)
  exact (hm j (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (show M ≤ _ by linarith only [h₁])

/-- Subtract two different local quotient recurrences while retaining
the denominators of the first. -/
def difference (w : Chain R) : Chain R where
  full i := v.full i - w.full i
  added := v.added
  near := v.near

def localError (w : Chain R) : ℝ :=
  ∑ i ∈ range n, (N (v.added i - w.added i) + N (v.near i - w.near i))

theorem difference_defect (w : Chain R) (i : ℕ) :
    (v.difference w).defect i =
      v.defect i - w.defect i + w.full i * (v.added i - w.added i) -
        w.full (i+1) * (v.near i - w.near i) := by
  simp only [defect, difference]
  ring

theorem compare (w : Chain R) (h : v.drift N n ≤ 1/2) {M : ℝ}
    (hw : ∀ i ≤ n, N (w.full i) ≤ M) {j : ℕ} (hj : j ≤ n) :
    N (v.full j - w.full j) ≤ 2 * (N (v.full 0 - w.full 0) +
      (v.loss N n + w.loss N n + M * v.localError N n w)) := by
  refine ((v.difference w).bound N n h hj).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  rw [loss, loss, loss, localError, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [difference_defect, mul_add, ← add_assoc]
  refine (map_sub_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add (map_sub_le_add N _ _) ?_)) ?_)
  · exact (map_mul_le_mul _ _ _).trans
      (mul_le_mul_of_nonneg_right (hw i hi'.le) (apply_nonneg _ _))
  · exact (map_mul_le_mul _ _ _).trans
      (mul_le_mul_of_nonneg_right (hw _ hi') (apply_nonneg _ _))

end Chain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
