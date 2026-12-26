module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Width

/-! A common count estimate for the two failed column tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open Matrix

theorem count_width {w n M L Q : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hw : M / L ^ 4 ≤ w) (hn : 0 ≤ n)
    (hu : Q ≤ 8 * w ^ 2 * n ^ 2 + L ^ 20 / M ^ 4 * n)
    (hd : 4 * w * n ≤ Real.sqrt Q) :
    w * n ≤ L ^ 24 / M ^ 5 := by
  have hwp := (div_pos hm (pow_pos hl 4)).trans_le hw
  rcases hn.eq_or_lt with he | he
  · rw [← he, mul_zero]
    positivity
  have h₁ := pow_le_pow_left₀ (by positivity) (hd.trans (Real.sqrt_le_sqrt hu)) 2
  rw [Real.sq_sqrt (by positivity)] at h₁
  have h₂ : w ^ 2 * n ≤ L ^ 20 / M ^ 4 := by
    apply le_of_mul_le_mul_right _ he
    linarith only [h₁, show 0 ≤ w ^ 2 * n ^ 2 by positivity]
  apply le_of_mul_le_mul_left _ (div_pos hm (pow_pos hl 4))
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ w * n)).trans ?_
  exact (show w * (w * n) = w ^ 2 * n by ring).trans_le
    (h₂.trans_eq (by field_simp))

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.count (r : ℕ) (hr : r ≤ b.m) (c : I → ℝ) (hc : 0 ≤ c)
    (hs : ∀ i, b.bin i ≠ r → c i = 0) (he : ∀ i, c i ^ 2 = c i)
    (hd : 4 * b.w r * (∑ i, c i) ≤ Real.sqrt (c ⬝ᵥ d.K *ᵥ c)) :
    b.w r * (∑ i, c i) ≤ L ^ 24 / M ^ 5 := by
  have hq := b.quadratic r hr c hc hs
  simp only [he] at hq
  exact count_width q.Mpos q.Lpos (b.lower _ hr) (Finset.sum_nonneg fun i _ => hc i) hq hd

theorem Bins.first_small : 4 * b.w 0 * L ≤ M / 4 := by
  have hm := q.Mpos
  have hl := q.Lpos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b.first (by norm_num : (0 : ℝ) ≤ 4)) hl.le).trans ?_
  field_simp
  linarith only [q.large]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
