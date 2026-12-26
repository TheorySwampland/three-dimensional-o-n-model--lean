module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Success

/-! The lower column test controls the denominator of the retained pairs.
The two bounds for the joint moment are multiplied, one from each endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


theorem low_minor {M B K y : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (hk : 0 ≤ K) (hy : 0 ≤ y)
    (hl : M * y / 4 ≤ Real.sqrt (B * (B + 2 * K))) :
    M ^ 2 * y ^ 2 ≤ 32 * B * (M * y + K) := by
  rcases le_total (M * y) B with he | he
  · linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hm hy),
      mul_nonneg hb hk, mul_nonneg hb (mul_nonneg hm hy)]
  have h₁ := pow_le_pow_left₀ (by positivity) hl 2
  rw [Real.sq_sqrt (by positivity)] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left he hb, sq_nonneg B]

theorem low_quotient {J M B K y L : ℝ} (hm : 0 < M) (hb : 0 < B)
    (hk : 0 ≤ K) (hy : 0 < y)
    (hl : M ^ 2 * y ^ 2 ≤ 32 * B * (M * y + K))
    (hj : J ^ 2 ≤ 132 * L * M ^ 2 * y * K) :
    J ^ 2 / B ≤ 4224 * L * K * (M * y + K) / y := by
  rw [div_le_div_iff₀ hb hy]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M ^ 2 * y)
  have h₁ := mul_le_mul_of_nonneg_right hl (sq_nonneg J)
  have h₂ := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ B * (M * y + K))
  linarith only [h₁, h₂]

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.charge_low (i j : I) (hi : b.Typical i) (hj : z ^ 3 ≤ d.x j)
    (hk : b.Retained i j) (hh : b.High i j) (hl : Low d M i j) :
    charge d t L i j ≤ 4224 * L * d.K i j * (M * d.x j + d.K i j) / d.x j := by
  have hm := q.Mpos
  have hy := (pow_pos q.zpos 3).trans_le hj
  have hx := q.zpos.trans_le (q.zsmall.trans hi.1)
  have hK := q.basic.K_nonneg i j
  have h₁ := mul_le_mul (b.joint_high_typical q i j hi hj hk hh)
    (b.joint_typical q i j hi) (q.joint_nonneg i j)
    ((q.joint_nonneg i j).trans (b.joint_high_typical q i j hi hj hk hh))
  have h₂ := low_minor hm.le (q.basic.B_nonneg i j) hK hy.le hl
  exact (min_le_left _ _).trans (low_quotient hm (q.Bpos i j hx hy) hK hy h₂
    (by linarith only [h₁]))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
