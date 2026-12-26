module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Loss

/-! Control the price and the low-count error at the final noise level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Finset
open Schedule (noise noise_pos noise_step noise_le_half noise_end level size copies)
variable {C D t b h Y L K M s X W H ε CL : ℝ} {R n J : ℕ} {Z f : ℝ → ℝ}

theorem Response.price_le (p : Response C D t b h Y L K M s R n X W H Z f)
    (hD : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hY : t*n ≤ Y) : W ≤ M+(D+2)*Y := by
  have h₁ : t^2*n ≤ Y := (mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith [mul_le_of_le_one_right ht.le ht']) (Nat.cast_nonneg n)).trans hY
  have h₂ : s*(1-s) ≤ 1 := (mul_le_of_le_one_right hs.1.le (sub_le_self _ hs.1.le)).trans hs.2.le
  have h₃ : 0 ≤ Y := (mul_nonneg ht.le (Nat.cast_nonneg _)).trans hY
  linarith only [p.price,hY,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_right h₂ h₃]

theorem fine_loss {σ : ℝ} (hb : 0 < b) (hbt : t ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K) (hY : t*n ≤ Y)
    (hs : σ ≤ t^2) (hx : 0 ≤ X) (hz : σ⁻¹ * W ≤ σ * X) :
    K / b * (σ*n + σ⁻¹*W) ≤ K*(Y+X) := by
  have hs₁ := hs.trans (show t^2 ≤ b*t by nlinarith only [mul_le_mul_of_nonneg_left hbt ht.le])
  have hs₂ := (hs.trans (show t^2 ≤ t by nlinarith [mul_le_of_le_one_right ht.le ht'])).trans hbt
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs₁
    (Nat.cast_nonneg (α := ℝ) n)) hK,
    mul_le_mul_of_nonneg_left hY (mul_nonneg hb.le hK),
    mul_le_mul_of_nonneg_left hz hK,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs₂ hx) hK]

def surcharge (D CL : ℝ) := D + 2 + CL + Real.exp (Angular.price D 3)

theorem surcharge_pos (hD : 0 ≤ D) (hl : 1 ≤ CL) : 0 < surcharge D CL := by
  have hc : 0 < CL := zero_lt_one.trans_le hl
  unfold surcharge
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
