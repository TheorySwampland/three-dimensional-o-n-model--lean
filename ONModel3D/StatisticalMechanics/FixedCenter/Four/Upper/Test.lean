module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Count

/-! The column tests and the spectral width of the discarded part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open scoped Classical

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.High (i j : I) : Prop := d.H i j ≤ L * d.x j * (d.x i + 4 * b.width i)

def Low (d : Data I) (M : ℝ) (i j : I) : Prop :=
  M * d.x j / 4 ≤ Real.sqrt (d.B i j * (d.B i j + 2 * d.K i j))

def Bins.failedHigh (r : ℕ) (j i : I) : ℝ :=
  if b.bin i = r ∧ ¬ b.High i j then 1 else 0

def Bins.failedLow (j i : I) : ℝ :=
  if b.Typical i ∧ ¬ Low d M i j then 1 else 0

def Bins.loss (i j : I) : ℝ :=
  (∑ r ∈ Finset.range (b.m + 1), b.w r * b.failedHigh r j i) +
    b.w 0 * b.failedLow j i

theorem Bins.failedHigh_nonneg (r : ℕ) (j : I) : 0 ≤ b.failedHigh r j := by
  intro i
  change 0 ≤ b.failedHigh r j i
  unfold Bins.failedHigh
  split <;> norm_num

theorem Bins.failedLow_nonneg (j : I) : 0 ≤ b.failedLow j := by
  intro i
  change 0 ≤ b.failedLow j i
  unfold Bins.failedLow
  split <;> norm_num

variable (q : Control d u h M z t L)
include q

theorem Bins.weight_nonneg (r : ℕ) (hr : r ≤ b.m) : 0 ≤ b.w r :=
  (div_nonneg q.Mpos.le (pow_pos q.Lpos 4).le).trans (b.lower _ hr)

theorem Bins.high_nonneg (i j : I) (r : ℕ) (hr : r ∈ Finset.range (b.m + 1)) :
    0 ≤ b.w r * b.failedHigh r j i :=
  mul_nonneg (b.weight_nonneg q r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
    (b.failedHigh_nonneg r j i)

theorem Bins.low_nonneg (i j : I) : 0 ≤ b.w 0 * b.failedLow j i :=
  mul_nonneg (b.weight_nonneg q _ (Nat.zero_le _)) (b.failedLow_nonneg j i)

theorem Bins.loss_nonneg (i j : I) : 0 ≤ b.loss i j :=
  add_nonneg (Finset.sum_nonneg (b.high_nonneg q i j)) (b.low_nonneg q i j)

theorem Bins.high_loss (i j : I) (he : ¬ b.High i j) : b.width i ≤ b.loss i j := by
  refine le_trans ?_ (le_add_of_nonneg_right (b.low_nonneg q i j))
  have h₁ := Finset.single_le_sum (b.high_nonneg q i j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (b.mem i)))
  refine le_trans ?_ h₁
  rw [Bins.failedHigh, ite_eq_left ⟨rfl, he⟩, mul_one, Bins.width]

theorem Bins.low_loss (i j : I) (hi : b.Typical i) (he : ¬ Low d M i j) :
    b.width i ≤ b.loss i j := by
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg (b.high_nonneg q i j)))
  rw [Bins.failedLow, ite_eq_left ⟨hi, he⟩, mul_one, Bins.width, hi.2.2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
