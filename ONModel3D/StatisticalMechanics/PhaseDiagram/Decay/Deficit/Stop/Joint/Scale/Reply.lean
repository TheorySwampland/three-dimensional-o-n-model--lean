module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Input

/-! The same gain factor pays both the moving low rows and the arbitrary bounded response. -/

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

theorem pos : 0 < r.a := h.base.trans_le h.lower
theorem hC : 0 < C := zero_lt_one.trans_le h.coefficient
theorem middle : 0 < r.t := by linarith [h.base,h.cap]
theorem extra_le : r.x ≤ r.k :=
  h.fit.trans (mul_le_of_le_one_right h.margin.le h.tiny_le)
theorem heat_pos (τ : ℝ) : 0 ≤ r.heat τ := by
  have := h.base
  unfold Rate.heat
  positivity
theorem sheet_pos (τ : ℝ) : 0 ≤ r.sheet C τ :=
  add_nonneg (h.heat_pos _) (mul_nonneg (mul_nonneg (by norm_num) h.energy) h.hC.le)
theorem moving_pos (τ : ℝ) : 0 ≤ r.moving τ :=
  mul_nonneg h.pos.le (add_nonneg (Real.sqrt_nonneg _) h.tiny.le)
theorem cubic_pos (τ : ℝ) : 0 ≤ r.cubic τ :=
  mul_nonneg h.margin.le (add_nonneg (Real.sqrt_nonneg _) h.tiny.le)

theorem low_le (hτ : τ ≤ 1) : r.low τ ≤ 80 * r.a := by
  have h₁ : √τ + r.ω ≤ 2 := by linarith [Real.sqrt_le_one.mpr hτ,h.tiny_le]
  unfold Rate.low Rate.moving
  linarith [mul_le_mul_of_nonneg_left h₁ h.pos.le]

theorem cubic_le (hτ : τ ≤ 1) : r.cubic τ ≤ 2 * r.k := by
  have h₁ : √τ + r.ω ≤ 2 := by linarith [Real.sqrt_le_one.mpr hτ,h.tiny_le]
  unfold Rate.cubic
  linarith [mul_le_mul_of_nonneg_left h₁ h.margin.le]

theorem heat_le (τ : ℝ) : 4 * r.heat τ ≤ r.t * √τ := by
  have h₁ := pow_le_one₀ h.positive.le h.small (n := 4)
  unfold Rate.heat
  linarith only [mul_le_mul_of_nonneg_right h.cap (Real.sqrt_nonneg τ),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Real.sqrt_nonneg τ) h.base.le)]

theorem thermal (τ : ℝ) : 4 * r.heat τ ≤ r.third τ :=
  (h.heat_le _).trans (le_add_of_nonneg_right h.extra.le)

theorem price_sheet (τ : ℝ) : r.sheet C τ ≤ r.third τ := by
  unfold Rate.sheet Rate.third
  linarith [h.heat_le τ,h.heat_pos τ,h.shift,h.extra]

theorem third_le (hτ : τ ≤ 1) : r.third τ ≤ r.a := by
  unfold Rate.third
  linarith [h.moderate,h.extra_le,h.room,h.lower,h.pos,
    mul_le_of_le_one_right h.middle.le (Real.sqrt_le_one.mpr hτ)]

theorem price_cubic (τ : ℝ) :
    16 * (r.y^3)⁻¹ * C * r.sheet C τ ≤ r.cubic τ := by
  have hy := h.positive
  have ha := mul_le_mul_of_nonneg_right h.cubic (mul_nonneg (Real.sqrt_nonneg τ)
    (pow_nonneg hy.le 3))
  rw [Rate.sheet,Rate.heat,Rate.cubic]
  have h₁ : 16 * C * (20 * √τ * r.y^4 * r.u + 3*r.E*C) ≤
      r.y^3 * (r.k * (√τ+r.ω)) := by linarith only [ha,h.negligible]
  field_simp
  linarith only [h₁]

end Fits

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
