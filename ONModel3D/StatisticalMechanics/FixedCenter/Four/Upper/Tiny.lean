module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.DiagonalSum
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Total

/-! The two cutoff events. Column summation uses the symmetric transverse kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ}

def tinyRow (d : Data I) (M z t L : ℝ) (i j : I) : ℝ :=
  if d.x i < z then M * charge d t L i j else 0

def tinyCol (d : Data I) (M z L : ℝ) (i j : I) : ℝ :=
  if d.x j < z ^ 3 then M * (5 * L / z ^ 2) * d.K i j else 0

def tinyCost (d : Data I) (M z t L : ℝ) (i j : I) : ℝ :=
  tinyRow d M z t L i j + tinyCol d M z L i j

variable (q : Control d u h M z t L)
include q

theorem Control.tinyRow_nonneg (i j : I) : 0 ≤ tinyRow d M z t L i j := by
  unfold tinyRow
  split
  · exact mul_nonneg q.Mpos.le (q.charge_nonneg i j)
  · exact le_rfl

theorem Control.tinyCol_nonneg (i j : I) : 0 ≤ tinyCol d M z L i j := by
  have hm := q.Mpos
  have hl := q.Lpos
  have hk := q.basic.K_nonneg i j
  unfold tinyCol
  split <;> positivity

theorem Control.tinyCost_nonneg (i j : I) : 0 ≤ tinyCost d M z t L i j :=
  add_nonneg (q.tinyRow_nonneg i j) (q.tinyCol_nonneg i j)

theorem Control.pay_tiny (i j : I) (ht : d.x i < z ∨ d.x j < z ^ 3) :
    M * charge d t L i j ≤ tinyCost d M z t L i j := by
  by_cases hi : d.x i < z
  · unfold tinyCost
    rw [tinyRow, ite_eq_left hi]
    exact le_add_of_nonneg_right (q.tinyCol_nonneg i j)
  refine le_trans ?_ (le_add_of_nonneg_left (q.tinyRow_nonneg i j))
  rw [tinyCol, ite_eq_left (ht.resolve_left hi), mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.charge_cut i j (le_of_not_gt hi)) q.Mpos.le

theorem Control.tinyRow_sum (i : I) :
    h * ∑ j, tinyRow d M z t L i j ≤ 3 * L * (z / M * atypical M (d.x i)) := by
  have hz := q.zpos
  have hm := q.Mpos
  have hl := q.Lpos
  have ha := atypical_nonneg M (d.x i)
  by_cases hi : d.x i < z
  · simp only [tinyRow, ite_eq_left hi, ← Finset.mul_sum, mul_left_comm h M]
    refine (mul_le_mul_of_nonneg_left (q.charge_sum i) hm.le).trans ?_
    rw [mul_left_comm M (3 * L)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hi.le hm.le).trans
        (tiny_pay hm (hi.trans_le q.zsmall) hz.le)) (by positivity)
  simp only [tinyRow, ite_eq_right hi, Finset.sum_const_zero, mul_zero]
  positivity

theorem Control.tinyCol_sum (j : I) :
    h * ∑ i, tinyCol d M z L i j ≤ 5 * L * (z / M * atypical M (d.x j)) := by
  have hz := q.zpos
  have hm := q.Mpos
  have hl := q.Lpos
  have ha := atypical_nonneg M (d.x j)
  by_cases hj : d.x j < z ^ 3
  · simp only [tinyCol, ite_eq_left hj, ← Finset.mul_sum,
      mul_left_comm h (M * _), q.Kcol j]
    refine (mul_le_mul_of_nonneg_left hj.le (by positivity : 0 ≤ M * (5 * L / z ^ 2))).trans ?_
    rw [show M * (5 * L / z ^ 2) * z ^ 3 = 5 * L * (M * z) by field_simp]
    exact mul_le_mul_of_nonneg_left
      (tiny_pay hm (hj.trans_le (q.cube.trans q.zsmall)) hz.le) (by positivity)
  simp only [tinyCol, ite_eq_right hj, Finset.sum_const_zero, mul_zero]
  positivity

theorem Control.tiny_sum :
    total h (tinyCost d M z t L) ≤ 8 * L * (z / M * tail M d.x) := by
  unfold tinyCost
  rw [total_add]
  refine (add_le_add (total_rows q.tinyRow_sum) (total_cols q.tinyCol_sum)).trans_eq ?_
  simp only [← Finset.mul_sum, tail]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
