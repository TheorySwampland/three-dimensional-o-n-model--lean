module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Exceptional

/-! The sampling, diagonal and regular-pair terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Upper

variable {n u α M h : ℝ} (c : Numeric u α M h) (hn : 0 ≤ n)
include c hn

theorem Numeric.regular_cost {U : ℝ}
    (hu : U ≤ slack u ^ 30 / Real.sqrt (probability u α) * n) :
    h * M * U ≤ 2 * rate u * (slack u ^ 30 * n) := by
  have hl := c.Lone
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg c.hpos.le c.Mpos.le)).trans ?_
  calc
    _ = h * M / Real.sqrt (probability u α) * (slack u ^ 30 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c.regular (by positivity)

theorem Numeric.residual_cost {V : ℝ}
    (hv : V ≤ slack u ^ 30 * probability u α * n) :
    M ^ 2 / balance u * V ≤ 4 * rate u * (slack u ^ 30 * n) := by
  have hl := c.Lone
  refine (mul_le_mul_of_nonneg_left hv (div_nonneg (sq_nonneg _) c.spos.le)).trans ?_
  calc
    _ = M ^ 2 * probability u α / balance u * (slack u ^ 30 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c.residual (by positivity)

theorem Numeric.linear_cost {A : ℝ}
    (ha : A ≤ 2 * u ^ 4 * n) :
    balance u * A ≤ 2 * rate u * (slack u ^ 30 * n) := by
  refine (mul_le_mul_of_nonneg_left ha c.spos.le).trans ?_
  calc
    _ = 2 * (balance u * u ^ 4) * n := by ring
    _ ≤ 2 * rate u * n := by gcongr; exact c.linear
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.enlarge hn)
      (mul_nonneg (by norm_num) c.rpos.le)

theorem Numeric.sampling_cost {δ : ℝ} (he : δ ≤ u ^ 10 * n) :
    n * (h / probability u α / M) + δ ≤ 3 * rate u * (slack u ^ 30 * n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.enlarge hn)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) c.rpos.le))
  linarith only [he, mul_le_mul_of_nonneg_right c.diagonal hn,
    mul_le_mul_of_nonneg_right c.error hn]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
