module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Success

/-! Atypical rows are bounded by their local second-harmonic sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.row (z t : ℝ) (i j : I) : ℝ :=
  if z ≤ d.x i then 154 * L ^ 17 * M * b.mass i / d.A i * joint d t L i j else 0

variable (q : Control d u h M z t L)
include q

theorem Bins.row_nonneg (i j : I) : 0 ≤ b.row z t i j := by
  have hl := q.Lpos
  have hm := q.Mpos
  have hw := b.mass_nonneg i
  have ha := q.basic.A_nonneg i
  have hJ := q.joint_nonneg i j
  unfold Bins.row
  split <;> positivity

theorem Bins.row_weight (i : I) (hi : ¬ b.Typical i) :
    2 * L * d.x i * (d.x i + 20 * b.width i) ≤ 154 * L ^ 17 * b.mass i := by
  have h₁ : d.x i * (d.x i + 20 * b.width i) ≤ 11 *
      (d.x i ^ 2 + b.width i ^ 2 + M ^ 2) := by
    linarith only [sq_nonneg (d.x i - b.width i), sq_nonneg (b.width i), sq_nonneg M]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (b.mass_sq q i hi)
    (by norm_num : (0 : ℝ) ≤ 11))
  linarith only [mul_le_mul_of_nonneg_left h₂ q.Lpos.le]

theorem Bins.joint_minor (i j : I) (hi : ¬ b.Typical i) (hj : z ^ 3 ≤ d.x j)
    (hk : b.Retained i j) (hh : b.High i j) :
    joint d t L i j * d.A i ≤ 154 * L ^ 17 * b.mass i * d.B i j := by
  have hl := q.Lpos
  have hx := q.basic.x_nonneg i
  have hw := b.width_pos q i
  have h₁ := mul_le_mul_of_nonneg_right (b.joint_high q i j hj hk hh) (q.basic.A_nonneg i)
  have h₂ := mul_le_mul_of_nonneg_left (q.basic.B_minor i j)
    (by positivity : 0 ≤ L * (d.x i + 20 * b.width i))
  have h₃ := mul_le_mul_of_nonneg_right (b.row_weight q i hi) (q.basic.B_nonneg i j)
  linarith only [h₁, h₂, h₃]

theorem Bins.pay_row (i j : I) (hx : z ≤ d.x i) (hy : z ^ 3 ≤ d.x j)
    (hi : ¬ b.Typical i) (hk : b.Retained i j) (hh : b.High i j) :
    M * charge d t L i j ≤ b.row z t i j := by
  have hp := q.zpos.trans_le hx
  have hB := q.Bpos i j hp ((pow_pos q.zpos 3).trans_le hy)
  have hA := (pow_pos hp 4).trans_le (q.basic.A_lower i)
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) q.Mpos.le).trans ?_
  rw [Bins.row, ite_eq_left hx, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hB hA]
  linarith only [mul_le_mul_of_nonneg_right (b.joint_minor q i j hi hy hk hh)
    (mul_nonneg q.Mpos.le (q.joint_nonneg i j))]

theorem Bins.row_sum (i : I) :
    h * ∑ j, b.row z t i j ≤ 308 * L ^ 17 * M * b.mass i := by
  have hl := q.Lpos
  have hm := q.Mpos
  have hw := b.mass_nonneg i
  by_cases hi : z ≤ d.x i
  · have hA := (pow_pos (q.zpos.trans_le hi) 4).trans_le (q.basic.A_lower i)
    simp only [Bins.row, ite_eq_left hi, ← Finset.mul_sum,
      mul_left_comm h (_ / d.A i)]
    refine (mul_le_mul_of_nonneg_left (q.joint_sum i hi)
      (by positivity : 0 ≤ 154 * L ^ 17 * M * b.mass i / d.A i)).trans_eq ?_
    field_simp
    ring
  simp only [Bins.row, ite_eq_right hi, Finset.sum_const_zero, mul_zero]
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
