module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Reply

/-! Marked and unrestricted scalar costs at one observation strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

variable {F : Factor A C p} {r : Rate} {τ : ℝ}
namespace Fits

variable (h : Fits F r L)
include h

theorem low_pos (τ : ℝ) : 0 ≤ r.low τ := mul_nonneg (by norm_num) (h.moving_pos τ)
theorem low_small (hτ : τ ≤ 1) : 2*(r.x + r.cubic τ) ≤ r.u := by
  linarith [h.extra_le,h.cubic_le hτ,h.room]

theorem total (hτ : τ ≤ 1) :
    F.principal * price L r.y * (r.low τ*(6*r.u+r.cubic τ) + (r.low τ)^2) +
      3*r.x + 2*(r.x+r.cubic τ) ≤ 10*r.k := by
  have h₁ := h.cubic_le hτ
  have h₂ := h.low_le hτ
  have h₃ : 6*r.u + r.cubic τ ≤ 8*r.a := by linarith [h.room,h.lower,h.pos]
  have h₄ : r.low τ*(6*r.u+r.cubic τ) + (r.low τ)^2 ≤ 10000 * r.a^2 := by
    have h₄' := mul_le_mul h₂ h₃ (add_nonneg (mul_nonneg (by norm_num) h.base.le) (h.cubic_pos _))
      ((h.low_pos _).trans h₂)
    nlinarith only [h₄',pow_le_pow_left₀ (h.low_pos _) h₂ 2,sq_nonneg r.a]
  have h₅ : 0 ≤ F.principal * price L r.y :=
    mul_nonneg F.drift.positive.le (by unfold price; positivity)
  linarith only [h₁,h.extra_le,h.principal,mul_le_mul_of_nonneg_left h₄ h₅]

theorem residual_le (τ : ℝ) : 2 * (r.x + r.cubic τ) ≤ r.plain τ := by
  have h₁ := mul_le_mul_of_nonneg_right h.slack
    (add_nonneg (Real.sqrt_nonneg τ) h.tiny.le)
  unfold Rate.cubic Rate.plain
  linarith only [h₁,h.fit,mul_nonneg h.margin.le (Real.sqrt_nonneg τ),
    mul_nonneg h.margin.le h.tiny.le]

theorem plain_total (hτ : τ ≤ 1) :
    F.principal * price L r.y * (2*r.low τ + r.low τ*r.cubic τ + (r.low τ)^2) +
      2*r.x ≤ r.plain τ := by
  have h₁ : 2 + r.cubic τ + r.low τ ≤ 84 := by
    linarith [h.cubic_le hτ,h.low_le hτ,h.room,h.lower,h.bound]
  have h₂ : 2*r.low τ + r.low τ*r.cubic τ + (r.low τ)^2 ≤ 3360*r.a*(√τ+r.ω) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ (h.low_pos τ)
    unfold Rate.low Rate.moving at h₃ ⊢
    linarith
  have h₃ : 0 ≤ F.principal * price L r.y :=
    mul_nonneg F.drift.positive.le (by unfold price; positivity)
  have hs := add_nonneg (Real.sqrt_nonneg τ) h.tiny.le
  have h₄ := mul_le_mul_of_nonneg_right h.plain hs
  have h₅ := mul_le_mul_of_nonneg_right h.slack hs
  unfold Rate.plain
  linarith only [h₄,h₅,h.fit,mul_nonneg h.margin.le (Real.sqrt_nonneg τ),
    mul_le_mul_of_nonneg_left h₂ h₃,mul_nonneg h.positive.le hs]

end Fits

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
