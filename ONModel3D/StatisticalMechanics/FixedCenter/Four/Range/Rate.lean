module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Power

/-! The surviving costs of exceptional columns and regular pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Upper

variable {u α M h : ℝ} (c : Numeric u α M h)
include c

theorem Numeric.column : h / (cutoff u α ^ 2 * M ^ 3) ≤ 2 * rate u := by
  have hu := c.pos
  have hm := c.Mpos
  have hz := c.zpos
  refine (div_le_div_of_nonneg_right c.hle (by positivity)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_pos_of_pos c.pos α).le c.lower 3)
        (sq_nonneg (cutoff u α)))).trans ?_)
  rw [cutoff, mul_div_assoc, ← Real.rpow_mul_natCast c.pos.le, ← Real.rpow_mul_natCast c.pos.le,
    ← Real.rpow_add c.pos, ← Real.rpow_sub c.pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge c.pos c.small
    (by norm_num [Q]; linarith only [c.αhi])) (by norm_num)

theorem Numeric.regular : h * M / Real.sqrt (probability u α) ≤ 2 * rate u := by
  have hp := c.ppos
  have hm := c.Mpos
  have hh := c.hpos
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hp c.sqrt)
    (le_trans ?_ c.diagonal)
  rw [div_le_iff₀ hp]
  field_simp
  exact pow_le_one₀ hm.le c.unit

theorem Numeric.residual : M ^ 2 * probability u α / balance u ≤ 4 * rate u := by
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.Mpos.le c.upper 2) c.ppos.le)
    c.spos.le).trans ?_
  rw [probability, balance, mul_pow, mul_assoc, mul_div_assoc,
    ← Real.rpow_mul_natCast c.pos.le, ← Real.rpow_add c.pos, ← Real.rpow_sub c.pos]
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge c.pos c.small
    (by norm_num; linarith only)) (by norm_num)

theorem Numeric.linear : balance u * u ^ 4 ≤ rate u := by
  rw [balance, ← Real.rpow_natCast u 4, ← Real.rpow_add c.pos]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num)

theorem Numeric.error : u ^ 10 ≤ rate u := by
  rw [← Real.rpow_natCast u 10]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num)

theorem Numeric.absorb : slack u ^ 112 * rate u ≤ Pressure.goal u := by
  rw [slack, rate, ← Real.rpow_mul_natCast c.pos.le, ← Real.rpow_add c.pos]
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
