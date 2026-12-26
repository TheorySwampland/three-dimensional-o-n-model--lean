module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Success

/-! The regular part of the joint moment and its row and column sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open scoped Classical

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.mask (t : ℝ) (i j : I) : ℝ :=
  if b.Typical i ∧ b.Typical j then joint d t L i j else 0

variable (q : Control d u h M z t L)
include q

theorem Bins.mask_nonneg (i j : I) : 0 ≤ b.mask t i j := by
  unfold Bins.mask
  split
  · exact q.joint_nonneg i j
  · exact le_rfl

theorem Bins.mask_le (i j : I) : b.mask t i j ≤ joint d t L i j := by
  unfold Bins.mask
  split
  · exact le_rfl
  · exact q.joint_nonneg i j

theorem Bins.mask_K (i j : I) : b.mask t i j ≤ 6 * M * d.K i j := by
  unfold Bins.mask
  split
  next he => exact b.joint_typical q i j he.1
  next => exact mul_nonneg (mul_nonneg (by norm_num) q.Mpos.le) (q.basic.K_nonneg i j)

theorem Bins.mask_row (i : I) : h * ∑ j, b.mask t i j ≤ 2 * d.A i := by
  by_cases hi : b.Typical i
  · exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => b.mask_le q i j) q.hpos.le).trans
      (q.joint_sum i (q.zsmall.trans hi.1))
  simp only [Bins.mask, hi, false_and, ite_false, Finset.sum_const_zero, mul_zero]
  exact mul_nonneg (by norm_num) (q.basic.A_nonneg i)

theorem Bins.mask_row_bound (i : I) : h * ∑ j, b.mask t i j ≤ 8 * M ^ 2 := by
  by_cases hi : b.Typical i
  · refine (b.mask_row q i).trans ?_
    linarith only [q.basic.A_upper i, pow_le_pow_left₀ (q.basic.x_nonneg i) hi.2.1 2]
  simp only [Bins.mask, hi, false_and, ite_false, Finset.sum_const_zero, mul_zero]
  positivity

theorem Bins.mask_col_bound (j : I) : h * ∑ i, b.mask t i j ≤ 12 * M ^ 2 := by
  have hm := q.Mpos
  by_cases hj : b.Typical j
  · refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => b.mask_K q i j) q.hpos.le).trans ?_
    rw [← Finset.mul_sum, mul_left_comm h (6 * M), q.Kcol j]
    linarith only [mul_le_mul_of_nonneg_left hj.2.1 hm.le]
  simp only [Bins.mask, hj, and_false, ite_false, Finset.sum_const_zero, mul_zero]
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
