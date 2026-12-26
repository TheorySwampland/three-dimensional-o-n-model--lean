module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Minor
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Row

/-! Atypical columns are charged to the transverse column sum. No inverse power of a small magnetization remains after summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.col (i j : I) : ℝ :=
  147840 * L ^ 17 * M * b.mass j / d.x j * d.K i j

variable (q : Control d u h M z t L)
include q

theorem Bins.col_nonneg (i j : I) : 0 ≤ b.col i j := by
  have hl := q.Lpos
  have hm := q.Mpos
  have hw := b.mass_nonneg j
  have hy := q.basic.x_nonneg j
  have hk := q.basic.K_nonneg i j
  unfold Bins.col
  positivity

theorem Bins.col_weight (i j : I) (hi : b.Typical i) (hj : ¬ b.Typical j)
    (hk : b.Retained i j) :
    M * d.x j + d.K i j ≤ 35 * L ^ 16 * b.mass j := by
  linarith only [b.retained_typical q i j hi hk, b.mass_sq q j hj,
    sq_nonneg (M - d.x j), sq_nonneg (M - b.width j), sq_nonneg M,
    sq_nonneg (d.x j), sq_nonneg (b.width j)]

theorem Bins.pay_col (i j : I) (hi : b.Typical i) (hj : ¬ b.Typical j)
    (hy : z ^ 3 ≤ d.x j) (hk : b.Retained i j) (hh : b.High i j) (hl : Low d M i j) :
    M * charge d t L i j ≤ b.col i j := by
  have hL := q.Lpos
  have hK := q.basic.K_nonneg i j
  have h₁ := mul_le_mul_of_nonneg_left (b.col_weight q i j hi hj hk)
    (by positivity : 0 ≤ 4224 * L * d.K i j)
  have h₂ := (b.charge_low q i j hi hy hk hh hl).trans
    (div_le_div_of_nonneg_right h₁ (q.basic.x_nonneg j))
  refine (mul_le_mul_of_nonneg_left h₂ q.Mpos.le).trans_eq ?_
  unfold Bins.col
  ring

theorem Bins.col_sum (j : I) :
    h * ∑ i, b.col i j ≤ 147840 * L ^ 17 * M * b.mass j := by
  have hl := q.Lpos
  have hm := q.Mpos
  have hw := b.mass_nonneg j
  simp only [Bins.col, ← Finset.mul_sum, mul_left_comm h (_ / d.x j), q.Kcol j]
  by_cases hj : d.x j = 0
  · rw [hj, mul_zero]
    positivity
  exact (div_mul_cancel₀ _ hj).le

theorem Bins.atypical_total {E : ℝ} (he : (∑ i, b.power i) ≤ E) :
    total h (fun i j => b.row z t i j + b.col i j) ≤
      148148 * L ^ 17 * (M * tail M d.x + E / M) := by
  have hl := q.Lpos
  rw [total_add]
  refine (add_le_add (total_rows (b.row_sum q)) (total_cols (b.col_sum q))).trans ?_
  simp only [← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.mass_le q he)
    (by positivity : 0 ≤ 148148 * L ^ 17))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
