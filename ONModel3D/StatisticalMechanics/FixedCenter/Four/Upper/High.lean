module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Test

/-! Counting failures of the upper bound on the third moment in a single column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open Matrix
open scoped Classical

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

theorem Bins.failedHigh_support (r : ℕ) (j i : I) (he : b.bin i ≠ r) :
    b.failedHigh r j i = 0 := by
  rw [Bins.failedHigh, ite_eq_right (fun e => he e.1)]

theorem Bins.failedHigh_square (r : ℕ) (j i : I) :
    b.failedHigh r j i ^ 2 = b.failedHigh r j i := by
  unfold Bins.failedHigh
  split <;> norm_num

theorem Bins.failedHigh_lower (r : ℕ) (j i : I) :
    L * d.x j * (b.failedHigh r j i * d.x i + 4 * b.w r * b.failedHigh r j i) ≤
      b.failedHigh r j i * d.H i j := by
  unfold Bins.failedHigh
  split
  next h₁ =>
    rw [one_mul, mul_one, one_mul, ← h₁.1]
    exact (lt_of_not_ge h₁.2).le
  next => simp

variable (q : Control d u h M z t L)
include q

theorem Bins.high_count (r : ℕ) (hr : r ≤ b.m) (j : I)
    (hj : u ^ 10 ≤ d.x j) (hp : 0 < d.x j) :
    b.w r * (∑ i, b.failedHigh r j i) ≤ L ^ 24 / M ^ 5 := by
  refine b.count q r hr _ (b.failedHigh_nonneg r j)
    (b.failedHigh_support r j) (b.failedHigh_square r j) ?_
  have hu := q.columns.high j hj _ (b.failedHigh_nonneg r j)
  have hd := Finset.sum_le_sum (s := Finset.univ) fun i _ => b.failedHigh_lower r j i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hd
  exact le_of_add_le_add_left (le_of_mul_le_mul_left (hd.trans hu) (mul_pos q.Lpos hp))

theorem Bins.high_total (j : I) (hj : u ^ 10 ≤ d.x j) (hp : 0 < d.x j) :
    ∑ i, ∑ r ∈ Finset.range (b.m + 1), b.w r * b.failedHigh r j i ≤
      L * (L ^ 24 / M ^ 5) := by
  have hm := q.Mpos
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun r hr =>
    b.high_count q r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) j hj hp).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right b.card (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
