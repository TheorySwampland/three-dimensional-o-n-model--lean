module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Price

/-! The bounded response retains its linear factor in the observation strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

theorem one_strength : 1 ≤ strength := by unfold strength; exact le_add_of_nonneg_right (by positivity)
theorem strength_pos : 0 < strength := zero_lt_one.trans_le one_strength

theorem strength_le {y τ : ℝ} (hτ : 0 ≤ τ) : One.Column.strength y τ ≤ strength * y^2 * τ := by
  unfold One.Column.strength strength
  linarith only [mul_nonneg (sq_nonneg y) hτ]

variable {F : Factor A C p} {r : Rate} {τ : ℝ}
namespace Fits

variable (h : Fits F r L)
include h

theorem error_nonneg (hτ : 0 ≤ τ) : 0 ≤ r.error τ :=
  mul_nonneg (mul_nonneg strength_pos.le (sq_nonneg _)) (add_nonneg hτ h.tiny.le)

theorem rising (hτ : 0 ≤ τ) : One.Column.strength r.y τ ≤ r.error τ :=
  (strength_le hτ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.tiny.le)
    (mul_nonneg strength_pos.le (sq_nonneg _)))

theorem small_rise (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) : One.Column.strength r.y τ ≤ F.strength :=
  (strength_le hτ).trans ((mul_le_of_le_one_right
    (mul_nonneg strength_pos.le (sq_nonneg _)) hτ').trans h.strength)

theorem response (hτ : τ ≤ 1) : r.error τ ≤ F.response := by
  have hs : τ+r.ω ≤ 2 := by linarith [h.tiny_le]
  unfold Rate.error
  linarith only [h.stable,mul_le_mul_of_nonneg_left hs
    (mul_nonneg strength_pos.le (sq_nonneg r.y))]

theorem response_price (hτ : 0 ≤ τ) : 200*(r.plain τ)^2 ≤ r.error τ := by
  have hw : r.ω^2 ≤ r.ω := pow_le_of_le_one h.tiny.le h.tiny_le (by decide)
  have h₁ : 200 * ((√τ+r.ω)^2/10000) ≤ τ+r.ω := by
    nlinarith only [Real.sq_sqrt hτ,hw,sq_nonneg (√τ-r.ω),hτ,h.tiny]
  have h₂ := mul_le_mul_of_nonneg_right one_strength
    (mul_nonneg (sq_nonneg r.y) (add_nonneg hτ h.tiny.le))
  unfold Rate.plain Rate.error
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg r.y)]

theorem stable_price (hτ : 0 ≤ τ) : F.stable * r.error τ ≤ τ + r.ω := by
  unfold Rate.error
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (add_nonneg hτ h.tiny.le) h.final

end Fits

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
