module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Regular

/-! The exponent budget, including the last multiplicative loss
for the comparison with the magnetic variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Upper

variable {n u α M h : ℝ} (c : Numeric u α M h) (hn : 0 ≤ n)
include c hn

theorem Numeric.allowance_le {U V E F A X δ : ℝ}
    (hu : U ≤ slack u ^ 30 / Real.sqrt (probability u α) * n)
    (hv : V ≤ slack u ^ 30 * probability u α * n)
    (he : E ≤ slack u ^ 30 * probability u α * n)
    (hf : F ≤ slack u ^ 30 / M ^ 2 * n)
    (ha : A ≤ 2 * u ^ 4 * n)
    (hx : X ≤ slack u ^ 30 * probability u α / M ^ 2 * n)
    (hd : δ ≤ u ^ 10 * n) :
    allowance n h (h / probability u α) M (cutoff u α) (balance u) U V E F A X δ ≤
      20 * rate u * (slack u ^ 30 * n) := by
  unfold allowance
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (c.sampling_cost hn hd) (c.tail_cost hn hx)) (c.width_cost hn he))
    (c.exceptional_cost hn he hf)) (c.regular_cost hn hu))
    (c.residual_cost hn hv)) (c.linear_cost hn ha)).trans_eq (by ring)

theorem Numeric.scalar {U V E F A X δ : ℝ}
    (hu : U ≤ slack u ^ 30 / Real.sqrt (probability u α) * n)
    (hv : V ≤ slack u ^ 30 * probability u α * n)
    (he : E ≤ slack u ^ 30 * probability u α * n)
    (hf : F ≤ slack u ^ 30 / M ^ 2 * n)
    (ha : A ≤ 2 * u ^ 4 * n)
    (hx : X ≤ slack u ^ 30 * probability u α / M ^ 2 * n)
    (hd : δ ≤ u ^ 10 * n) :
    slack u * (slack u ^ 80 *
      allowance n h (h / probability u α) M (cutoff u α) (balance u) U V E F A X δ) ≤
        Pressure.goal u * n := by
  have hl := c.Lone
  have hr := c.rpos
  calc
    _ ≤ slack u * (slack u ^ 80 * (20 * rate u * (slack u ^ 30 * n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (c.allowance_le hn hu hv he hf ha hx hd) (by positivity)) (by positivity)
    _ ≤ slack u * (slack u ^ 80 * (slack u * rate u * (slack u ^ 30 * n))) := by
      gcongr
      linarith only [c.large]
    _ = slack u ^ 112 * rate u * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c.absorb hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
