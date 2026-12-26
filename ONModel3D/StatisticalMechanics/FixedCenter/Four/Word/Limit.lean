module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit

/-! Absorbing the logarithmic cost into an arbitrarily small exponent loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open Filter
open scoped Topology

variable {d r β v : ℝ}

theorem log_cutoff_le (hv : 0 < v) :
    Real.log (2 / v) ≤ Five.Schedule.size v := by
  rw [Real.log_div (by norm_num) hv.ne', Five.Schedule.size]
  linarith only [Five.Schedule.level_ge v, neg_le_abs (Real.log v),
    abs_nonneg (Real.log v), Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem eventually_shift_le (N : ℕ+) (β : ℝ) (k m : ℕ) (hd : d < 1) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), shift N β k m v ≤ v ^ d := by
  let a := factor N β m * (m + 1 : ℝ)
  let j := 7 * m + 8 * k
  have ha : 0 < a := mul_pos (factor_pos _ _ _) (by positivity)
  have ht := (Five.Schedule.size_pow_zero j (sub_pos.mpr hd)).const_mul a
  simp only [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin, Outside.eventually_large 0,
    ht.eventually_le_const zero_lt_one] with v hv hl hv'
  change 0 < v at hv
  have h₁ := pow_le_pow_left₀ hl (log_cutoff_le hv) j
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos hv (1 - d)).le) ha.le
  calc
    _ = a * (Real.log (2 / v) ^ j * v ^ (1 - d)) * v ^ d := by
      rw [mul_assoc a, mul_assoc (Real.log (2 / v) ^ j), ← Real.rpow_add hv, sub_add_cancel, Real.rpow_one]
      unfold a j shift overhead
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_pos_of_pos hv d).le (h₂.trans hv')


theorem eventually_shift (N : ℕ+) (k m : ℕ) (hβ : 0 < β)
    (hd : 0 < d) (hr : d < r) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), Scale β m v ∧
      0 < shift N β k m v ∧ shift N β k m v ≤ 1 ∧ shift N β k m v ^ r ≤ v ^ d := by
  have hr' := hd.trans hr
  have h := eventually_shift_le N β k m ((div_lt_one hr').mpr hr)
  filter_upwards [h, eventually_scale hβ m] with v hv hv'
  have h₁ := hv'.shift_pos N k
  refine ⟨hv', h₁, hv.trans (Real.rpow_le_one hv'.pos.le hv'.small (by positivity)), ?_⟩
  refine (Real.rpow_le_rpow h₁.le hv hr'.le).trans_eq ?_
  rw [← Real.rpow_mul hv'.pos.le, div_mul_cancel₀ _ hr'.ne']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
