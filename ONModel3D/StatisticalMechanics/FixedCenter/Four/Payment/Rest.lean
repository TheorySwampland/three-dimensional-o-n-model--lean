module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Work
import Mathlib.Tactic

/-! Keep the factor C/L on the doubled gain. On the remaining terms it
suffices to bound that factor by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b C L R Small)
open Four.Closure (power)

def restPrice (D W P : ℝ) :=
  4 * (2*D+W) + 8 * (2:ℝ)^30 * P * (2*(D+6)+6)

def ratio (β t : ℝ) := C β t / L t

variable {β t D W P n : ℝ} (h : Small β t)
include h

theorem ratio_nonneg : 0 ≤ ratio β t := div_nonneg (center_nonneg h) h.lambda.le

theorem count_le (hD : 0 ≤ D) (hn : 0 ≤ n) (hr : ratio β t ≤ 1) (g : ℝ) :
    C β t * (2 / L t * (g + D*t^2*n +
      6*n*Real.exp (-(L t * (1/(2*b t)) / 192)))) ≤
      2 * ratio β t * g + 2 * (D+6) * t^power * n := by
  have ht := h.pos
  have hu : D*t^2*n + 6*n*Real.exp (-(L t * (1/(2*b t)) / 192)) ≤
      (D+6) * t^power * n := by
    linarith only [mul_le_mul_of_nonneg_left (square_le h) (mul_nonneg hD hn),
      mul_le_mul_of_nonneg_left (h.tail.trans (small_le h)) hn]
  have he := mul_le_mul_of_nonneg_left hu (ratio_nonneg h)
  have hf := mul_le_mul_of_nonneg_right hr (show 0 ≤ (D+6) * t^power * n by positivity)
  rw [← mul_assoc (C β t), show C β t * (2 / L t) = 2 * ratio β t by unfold ratio; ring]
  linarith only [he,hf]

theorem rest_le (hD : 0 ≤ D) (hW : 0 ≤ W) (hP : 0 ≤ P) (hn : 0 ≤ n)
    (hr : ratio β t ≤ 1) (g : ℝ) :
    Pay.rest β D W P t n (6*n) g ≤
      2^34 * P * ratio β t * g + restPrice D W P * t^power * n := by
  have h₁ := mul_le_mul_of_nonneg_left (power_le h (show power ≤ (0.5005:ℝ) by
    norm_num [power])) (show 0 ≤ (2*D+W)*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (count_le h hD hn hr g) hP
  have h₃ := mul_le_mul_of_nonneg_left (floor_le h) (mul_nonneg hP hn)
  unfold Pay.rest restPrice
  rw [mul_assoc (6*n) (C β t ^ 2), mul_div_assoc (6*n)]
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
