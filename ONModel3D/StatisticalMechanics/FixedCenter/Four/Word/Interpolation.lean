module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Small

/-! Interpolation of the first and fourth auxiliary moments without Hölder constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


theorem interpolate {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 1 ≤ b * a ^ 2) : x ^ 2 ≤ a * x + b * x ^ 4 := by
  rcases le_total x a with h | h
  · exact (show x ^ 2 = x * x by ring).trans_le
      ((mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right (by positivity)))
  have he := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) hb)
  have h₁ := le_mul_of_one_le_left (sq_nonneg x) he
  linarith only [h₁, mul_nonneg ha hx]

theorem Small.interpolate {t x : ℝ} (h : Small t) (hx : 0 ≤ x) :
    x ^ 2 ≤ t ^ (0.1181 : ℝ) * x + t ^ (-0.2363 : ℝ) * x ^ 4 := by
  refine Word.interpolate hx (Real.rpow_pos_of_pos h.pos _).le
    (Real.rpow_pos_of_pos h.pos _).le ?_
  rw [← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.pos h.unit (by norm_num)

theorem Small.second {t A B C Y : ℝ} (h : Small t)
    (hi : Y ≤ t ^ (0.1181 : ℝ) * A + t ^ (-0.2363 : ℝ) * B)
    (h₁ : t ^ (1.6173 : ℝ) * A ≤ C) (h₄ : t ^ (1.2629 : ℝ) * B ≤ C) :
    Y ≤ 2 * t ^ (-1.4992 : ℝ) * C := by
  refine hi.trans ?_
  rw [show (0.1181 : ℝ) = -1.4992 + 1.6173 by norm_num,
    show (-0.2363 : ℝ) = -1.4992 + 1.2629 by norm_num,
    Real.rpow_add h.pos, Real.rpow_add h.pos, mul_assoc, mul_assoc]
  have hp := (Real.rpow_pos_of_pos h.pos (-1.4992 : ℝ)).le
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
    (mul_le_mul_of_nonneg_left h₄ hp)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
