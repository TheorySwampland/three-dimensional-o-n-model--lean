module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reinserting the true order-zero weights in the path comparison.
The prefix weight is a product of local likelihood ratios, so it
satisfies the step identity exactly. Only its terminal value needs to
be compared with the true likelihood ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain

open Finset PowerSeries

variable {k n m : ℕ} {a r p q δ : ℝ}
    {s : Chain ℝ} {u : Chain Shift} {v : Chain Direction}

/-- The local probabilities at the second base, in units of the first.
For a full prefix the weight is the ratio of the two approximate path
probabilities. -/
def weighted (v : Chain Direction) (s : Chain ℝ) : Chain Direction where
  full i := C (s.full i) * v.full i
  near i := C (s.near i) * v.near i
  added i := C (s.added i) * v.added i

def Balanced (s : Chain ℝ) (n : ℕ) : Prop :=
  ∀ i < n, s.full (i+1) * s.near i = s.full i * s.added i ∧
    |s.full i * s.added i| ≤ 4

theorem defect_weighted (h : s.Balanced n) (v : Chain Direction) {i : ℕ} (hi : i < n) :
    (v.weighted s).defect i = C (s.full i * s.added i) * v.defect i := by
  simp only [defect, weighted]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (C (s.full i)), ← map_mul, ← map_mul, (h i hi).1,
    mul_sub]

theorem loss_weighted (h : s.Balanced n) (v : Chain Direction) (k : ℕ) (a : ℝ) :
    (v.weighted s).loss (testNorm k a) n ≤ 4 * v.loss (testNorm k a) n := by
  rw [loss, loss, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [defect_weighted h _ (mem_range.mp hi), test_scale]
  exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)).2 (apply_nonneg _ _)

theorem true_ratio (h : |p/q - s.full n| ≤ δ) (v : Chain Direction)
    (hb : testNorm k a (v.full n) ≤ 6) :
    testNorm k a (C (p/q) * v.full n - (v.weighted s).full n) ≤ 6 * δ := by
  simp only [weighted]
  rw [← sub_mul, ← map_sub, test_scale, mul_comm (6:ℝ)]
  exact mul_le_mul h hb (apply_nonneg _ _) ((abs_nonneg _).trans h)

/-- Good-atom inputs for the two formal paths. The first step may be
the whole top box, with the empty record as its prior. -/
structure Regular (u : Chain Shift) (v : Chain Direction) (s : Chain ℝ)
    (n k m : ℕ) (a r : ℝ) : Prop where
  balanced : s.Balanced n
  start : s.full 0 = 1
  left : u.full 0 = 1
  right : v.full 0 = 1
  leftDrift : u.drift (radius (testNorm k a) m r) n ≤ 1/4
  rightDrift : v.drift (testNorm k a) n ≤ 1/2
  leftLoss : u.loss (radius (testNorm k a) m r) n ≤ 1
  rightLoss : v.loss (testNorm k a) n ≤ 1
  comparison : (v.weighted s).localError (testNorm k a) n (u.evaluated m) ≤ 1/4

/-- The terminal record pays for the local changes of base, both
separation errors, the omitted high degrees and the replacement of the
final ratio. There is no factor exponential in the number of steps. -/
theorem Regular.complete (h : Regular u v s n k m a r)
    (hr : 1 ≤ r) (hpq : |p/q - s.full n| ≤ δ) :
    testNorm k a (C (p/q) * v.full n - read m (u.full n)) ≤
      6 * δ + 2 * (4 * v.loss (testNorm k a) n +
        (u.loss (radius (testNorm k a) m r) n + n * (24 * (r⁻¹)^(m+1))) +
        6 * (v.weighted s).localError (testNorm k a) n (u.evaluated m)) := by
  have h₁ : radius (testNorm k a) m r (u.full 0) ≤ 2 := by
    rw [h.left, radius_one, test_one]; norm_num
  have h₂ : testNorm k a (v.full 0) ≤ 2 := by rw [h.right, test_one]; norm_num
  have h₃ := true_ratio hpq v (small_full h.rightDrift h₂ h.rightLoss (le_refl n))
  have h₄ := substitute (test_one k a).le hr h.leftDrift h₁ h.leftLoss h.comparison (le_refl n)
  have h₅ : (v.weighted s).full 0 = 1 := by simp [weighted, h.start, h.right]
  rw [h₅, h.left, read_one, sub_self, map_zero, zero_add] at h₄
  have ht := (map_add_le_add (testNorm k a) _ _).trans (add_le_add h₃ h₄)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (loss_weighted h.balanced _ _ _) le_rfl) le_rfl) (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain
