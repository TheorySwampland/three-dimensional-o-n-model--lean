module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Low
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Joint
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Total

/-! Total price of the exceptional columns after both spectral tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.failed (z : ℝ) (i j : I) : ℝ :=
  if z ^ 3 ≤ d.x j then 40 * M * L / z ^ 2 * b.width j * b.loss i j else 0

variable (q : Control d u h M z t L)
include q

theorem Bins.failed_nonneg (i j : I) : 0 ≤ b.failed z i j := by
  have h₀ := b.width_pos q j
  have h₁ := b.loss_nonneg q i j
  have hm := q.Mpos
  have hl := q.Lpos
  unfold Bins.failed
  split <;> positivity

theorem Bins.pay_failed (i j : I) (hi : z ≤ d.x i) (hj : z ^ 3 ≤ d.x j)
    (hk : b.Retained i j) (he : b.width i ≤ b.loss i j) :
    M * charge d t L i j ≤ b.failed z i j := by
  have hm := q.Mpos
  have hl := q.Lpos
  have hw := b.width_pos q j
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he hw.le) (by norm_num : (0 : ℝ) ≤ 8))
  rw [Bins.failed, ite_eq_left hj]
  refine (mul_le_mul_of_nonneg_left ((q.charge_cut i j hi).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) hm.le).trans_eq ?_
  ring

theorem Bins.failed_sum (j : I) :
    h * ∑ i, b.failed z i j ≤ 80 * L ^ 26 * h / (z ^ 2 * M ^ 4) * b.width j := by
  have hm := q.Mpos
  have hl := q.Lpos
  have hh := q.hpos
  have hz := q.zpos
  have hw := b.width_pos q j
  by_cases hj : z ^ 3 ≤ d.x j
  · simp only [Bins.failed, ite_eq_left hj, ← Finset.mul_sum]
    have h₁ := b.loss_sum q j (q.ule.trans hj) ((pow_pos hz 3).trans_le hj)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ 40 * M * L / z ^ 2 * b.width j)) hh.le).trans_eq ?_
    field_simp
    ring
  simp only [Bins.failed, ite_eq_right hj, Finset.sum_const_zero, mul_zero]
  positivity

theorem Bins.failed_total {E : ℝ} (he : (∑ i, b.power i) ≤ E) :
    total h (b.failed z) ≤ 80 * L ^ 26 *
      (h / (z ^ 2 * M ^ 3) * (Fintype.card I + E / M ^ 4)) := by
  have hm := q.Mpos
  have hl := q.Lpos
  have hh := q.hpos
  have hz := q.zpos
  refine (total_cols (b.failed_sum q)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (b.width_sum q he)
    (by positivity : 0 ≤ 80 * L ^ 26 * h / (z ^ 2 * M ^ 4))).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
