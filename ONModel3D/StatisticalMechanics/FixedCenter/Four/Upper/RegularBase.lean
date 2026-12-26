module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Mask

/-! In the first bin the retained covariance is small enough to give a direct lower bound on the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.first_width : b.w 0 ≤ M / 16 := by
  have h₀ := b.weight_nonneg q _ (Nat.zero_le _)
  linarith only [b.first_small q, le_mul_of_one_le_right h₀ q.one]

theorem Bins.typical_B (i j : I) (hi : b.Typical i) (hj : b.Typical j)
    (hk : b.Retained i j) : M ^ 2 ≤ 8 * d.B i j := by
  have hm := q.Mpos
  rw [Bins.Retained, Bins.width, Bins.width, hi.2.2, hj.2.2, ← sq] at hk
  have h₁ := pow_le_pow_left₀ (b.weight_nonneg q _ (Nat.zero_le _)) (b.first_width q) 2
  have h₂ := mul_le_mul hi.1 hj.1 (by positivity) (q.basic.x_nonneg i)
  linarith only [hk, h₁, h₂, q.basic.B_lower i j, sq_nonneg M]

theorem Bins.typical_charge (i j : I) (hi : b.Typical i) (hj : b.Typical j)
    (hk : b.Retained i j) : M * charge d t L i j ≤ 48 * d.K i j * joint d t L i j := by
  have hm := q.Mpos
  have hb := b.typical_B q i j hi hj hk
  have hB := q.Bpos i j ((by positivity : (0 : ℝ) < M / 2).trans_le hi.1)
    ((by positivity : (0 : ℝ) < M / 2).trans_le hj.1)
  have hJ := q.joint_nonneg i j
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hB]
  have h₁ := mul_le_mul_of_nonneg_right (b.joint_typical q i j hi) (mul_nonneg hm.le hJ)
  have h₂ := mul_le_mul_of_nonneg_right hb (mul_nonneg (q.basic.K_nonneg i j) hJ)
  linarith only [h₁, h₂]

omit [Fintype I] q in
theorem split_cost {M K J g a b σ : ℝ} (hm : 0 < M) (hk : 0 ≤ K) (hj : 0 ≤ J)
    (hu : J ≤ 6 * M * K) (hd : K ≤ g + a + b) (hs : 0 < σ) :
    48 * K * J ≤ 1152 * M * g ^ 2 + 48 / σ * (a ^ 2 * J + b ^ 2 * J + 2 * σ ^ 2 * J) := by
  rcases le_total K (2 * g) with h₁ | h₁
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk h₁ 2) hm.le
    linarith only [h₂, mul_le_mul_of_nonneg_left hu hk]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  have h₂ : K * σ ≤ a ^ 2 + b ^ 2 + 2 * σ ^ 2 := by
    have h₃ : K ≤ 2 * (a + b) := by linarith only [h₁, hd]
    linarith only [mul_le_mul_of_nonneg_right h₃ hs.le, sq_nonneg (a - σ), sq_nonneg (b - σ)]
  linarith only [mul_le_mul_of_nonneg_right h₂ hj]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
