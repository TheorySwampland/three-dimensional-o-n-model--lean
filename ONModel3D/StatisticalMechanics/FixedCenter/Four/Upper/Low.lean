module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.High

/-! The low test uses only the first bin and the lower bound on a typical magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open Matrix
open scoped Classical

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

theorem Bins.failedLow_support (j i : I) (he : b.bin i ≠ 0) : b.failedLow j i = 0 := by
  rw [Bins.failedLow, ite_eq_right (fun e => he e.1.2.2)]

theorem Bins.failedLow_square (j i : I) : b.failedLow j i ^ 2 = b.failedLow j i := by
  unfold Bins.failedLow
  split <;> norm_num

variable (q : Control d u h M z t L)
include q

theorem Bins.failedLow_upper (j i : I) :
    b.failedLow j i * Real.sqrt (d.B i j * (d.B i j + 2 * d.K i j)) ≤
      d.x j * (b.failedLow j i * d.x i - 4 * b.w 0 * L * b.failedLow j i) := by
  unfold Bins.failedLow
  split
  next h₁ =>
    rw [one_mul, one_mul, mul_one]
    have hh : M / 4 ≤ d.x i - 4 * b.w 0 * L := by
      linarith only [b.first_small q, h₁.1.1]
    refine (lt_of_not_ge h₁.2).le.trans ?_
    exact (show M * d.x j / 4 = d.x j * (M / 4) by ring).trans_le
      (mul_le_mul_of_nonneg_left hh (q.basic.x_nonneg j))
  next => simp

theorem Bins.low_count (j : I) (hj : u ^ 10 ≤ d.x j) (hp : 0 < d.x j) :
    b.w 0 * (∑ i, b.failedLow j i) ≤ L ^ 24 / M ^ 5 := by
  refine b.count q 0 (Nat.zero_le _) _ (b.failedLow_nonneg j)
    (b.failedLow_support j) (b.failedLow_square j) ?_
  have hd := q.columns.low j hj _ (b.failedLow_nonneg j)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => b.failedLow_upper q j i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
  have h₁ := le_of_mul_le_mul_left (hd.trans hu) hp
  apply le_of_mul_le_mul_left _ q.Lpos
  linarith only [h₁]

theorem Bins.loss_sum (j : I) (hj : u ^ 10 ≤ d.x j) (hp : 0 < d.x j) :
    ∑ i, b.loss i j ≤ 2 * L ^ 25 / M ^ 5 := by
  have hm := q.Mpos
  unfold Bins.loss
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (b.high_total q j hj hp) (b.low_count q j hj hp)).trans ?_
  refine (add_le_add_right (le_mul_of_one_le_left
    (by positivity : 0 ≤ L ^ 24 / M ^ 5) q.one) _).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
