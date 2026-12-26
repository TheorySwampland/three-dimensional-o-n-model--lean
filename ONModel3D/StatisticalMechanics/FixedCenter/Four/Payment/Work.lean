module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Power
import Mathlib.Tactic

/-! The drift estimate costs one copy of the original gain plus a
power-small term per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b C L R Small)
open Four.Closure (power)

def workPrice (D : ℝ) := (2:ℝ)^36 * (2*D + 205)

variable {β D t n : ℝ} (h : Small β t)

include h

theorem eta_le :
    b t * Excess.η (b t) (R β t) * (1 + C β t) ≤ 2 * t^power := by
  have hc := center_nonneg h
  have hb := h.time
  have h₁ : b t * (1 + C β t) ≤ 2 := by linarith only [h.unit,center_time h]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.eta hb.le)
    (show 0 ≤ 1 + C β t by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul h₁ (small_le h) h.pos.le two_pos.le

theorem work_le (hD : 0 ≤ D) (hn : 0 ≤ n) (g : ℝ) :
    Pay.work β D t n (6*n) g ≤ 2^36 * g + workPrice D * t^power * n := by
  have h₁ := mul_le_mul_of_nonneg_left (square_le h) (mul_nonneg hD hn)
  have h₂ := mul_le_mul_of_nonneg_left (root_le h)
    (show 0 ≤ D*n + 6*n by positivity)
  rw [← mul_div_assoc] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h.leaf.trans (small_le h)) hn
  have h₄ := mul_le_mul_of_nonneg_right (eta_le h) hn
  have h₅ := mul_le_mul_of_nonneg_left (small_le h) hn
  unfold Pay.work workPrice
  linarith only [h₁,h₂,h₃,h₄,h₅]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
