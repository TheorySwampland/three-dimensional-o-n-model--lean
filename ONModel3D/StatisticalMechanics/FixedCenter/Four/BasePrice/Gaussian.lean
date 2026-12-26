module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Price

/-! A uniform cost for changing a Gaussian likelihood. The old center
is bounded by the reciprocal scale of the change in mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice

open scoped InnerProductSpace

def constant (β : ℝ) := Real.exp (12*β + 12*(22+2*β))

theorem constant_pos (β : ℝ) : 0 < constant β := Real.exp_pos _

theorem gaussian {β C : ℝ} (hβ : 0 < β) {a b z w : ℂ}
    (hb : ‖b‖ ≤ 2*β) (hz : ‖z‖ ≤ C)
    (ha : ‖b-a‖ * C ≤ 16*β) (hw : ‖w-z‖ ≤ 3) :
    Fill.likelihood β a z ≤ Real.exp (22+2*β) * Fill.likelihood β b w := by
  have h₁ : ⟪z,a-b⟫_ℝ ≤ 16*β := by
    refine (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans ?_
    rw [norm_sub_rev a b, mul_comm]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ha
  have h₂ : ⟪z-w,b⟫_ℝ ≤ 3*(2*β) := by
    refine (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans ?_
    rw [norm_sub_rev z w]
    exact mul_le_mul hw hb (norm_nonneg _) (by norm_num)
  rw [inner_sub_right] at h₁
  rw [inner_sub_left] at h₂
  rw [Fill.likelihood_eq hβ, Fill.likelihood_eq hβ, ← Real.exp_add, Real.exp_le_exp,
    ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity : 0 < 2*β),
    norm_sub_sq_real, norm_sub_sq_real]
  linarith only [h₁, h₂, sq_nonneg ‖a‖, pow_le_pow_left₀ (norm_nonneg _) hb 2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice
end
