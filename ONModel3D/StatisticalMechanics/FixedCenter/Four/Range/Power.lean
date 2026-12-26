module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Parameter

/-! Monomial comparisons, uniform on the whole magnetization interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Upper

variable {u α M h : ℝ} (c : Numeric u α M h)
include c

theorem Numeric.hle : h ≤ 2 * u ^ (Q - α) := by
  rw [Real.rpow_sub c.pos, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos c.pos _)]
  exact (mul_le_mul_of_nonneg_left c.lower c.hpos.le).trans c.product

theorem Numeric.tle : h / probability u α ≤ 2 * u ^ (8.02 + α) := by
  refine (div_le_div_of_nonneg_right c.hle c.ppos.le).trans ?_
  rw [probability, mul_div_assoc, ← Real.rpow_sub c.pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge c.pos c.small
    (by unfold Q; linarith only)) (by norm_num)

theorem Numeric.tiny : h / probability u α * slack u ≤ cutoff u α ^ 3 := by
  calc
    _ ≤ 2 * u ^ (8.02 + α) * slack u :=
      mul_le_mul_of_nonneg_right c.tle (zero_le_one.trans c.Lone)
    _ ≤ slack u * u ^ (8.02 + α) * slack u := by
      have hu := c.pos
      have hL := c.Lone
      gcongr
      linarith only [c.large]
    _ ≤ _ := by
      rw [cutoff, slack, ← Real.rpow_add c.pos, ← Real.rpow_add c.pos,
        ← Real.rpow_mul_natCast c.pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num; linarith only [c.αlo])

theorem Numeric.zsmall : cutoff u α ≤ M / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 2 ≤ slack u by linarith only [c.large]) c.zpos.le) (le_trans ?_ c.lower)
  rw [cutoff, slack, ← Real.rpow_add c.pos]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by linarith only [c.αhi])

theorem Numeric.ule : u ^ 10 ≤ cutoff u α ^ 3 := by
  rw [cutoff, ← Real.rpow_natCast u 10, ← Real.rpow_mul_natCast c.pos.le]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num; linarith only [c.αhi])

theorem Numeric.geometry : Geometry u M (cutoff u α) (h / probability u α) (slack u) :=
  ⟨c.Mpos, c.unit, c.zpos, c.zsmall, div_pos c.hpos c.ppos, c.tiny, c.ule, c.large⟩

theorem Numeric.diagonal : h / probability u α / M ≤ 2 * rate u := by
  have hu := c.pos
  refine (div_le_div_of_nonneg_right c.tle c.Mpos.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos c.pos α) c.lower).trans ?_)
  rw [mul_div_assoc, ← Real.rpow_sub c.pos, add_sub_cancel_right]
  exact le_rfl

theorem Numeric.rare : probability u α / M ≤ rate u := by
  refine (div_le_div_of_nonneg_left c.ppos.le
    (Real.rpow_pos_of_pos c.pos _) c.lower).trans ?_
  rw [probability, ← Real.rpow_sub c.pos]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by linarith only [c.αhi])

theorem Numeric.tiny_rare : cutoff u α * probability u α / M ^ 3 ≤ rate u := by
  have hu := c.pos
  refine (div_le_div_of_nonneg_left (mul_nonneg c.zpos.le c.ppos.le) (by positivity)
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos c.pos α).le c.lower 3)).trans ?_
  rw [probability, cutoff, ← Real.rpow_add c.pos, ← Real.rpow_mul_natCast c.pos.le,
    ← Real.rpow_sub c.pos]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num; linarith only [c.αhi])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
