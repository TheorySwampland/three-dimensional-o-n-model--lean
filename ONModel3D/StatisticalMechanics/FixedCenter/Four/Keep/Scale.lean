module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Definition

/-! The loss from the short history and from the common contraction
of the amplitude is bounded by absolute constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

namespace Scale

variable (h : Scale m Δ b C δ)
include h

theorem nonneg : 0 ≤ b :=
  (mul_nonneg (Nat.cast_nonneg _) h.step.le).trans h.horizon

theorem squared : 1 ≤ C^2 := one_le_pow₀ h.large

theorem short : (m:ℝ)*Δ ≤ 1 := by
  have hb := le_mul_of_one_le_right h.nonneg (one_le_pow₀ h.large : 1 ≤ C^8)
  exact h.horizon.trans (hb.trans (h.small.trans (by norm_num)))

theorem exponent : Likelihood.L C (C^2) * (16*b) ≤ 28125 := by
  have hu : 1 + C + C^2 ≤ 3*C^2 := by nlinarith only [h.large, h.squared]
  have hp : 0 ≤ C := zero_le_one.trans h.large
  have he : (1 + C + C^2)^2 ≤ 9*C^8 := by
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    rw [mul_pow, ← pow_mul]
    norm_num
    exact pow_le_pow_right₀ h.large (by decide)
  unfold Likelihood.L
  linarith only [mul_le_mul_of_nonneg_right he h.nonneg, h.small]

theorem sqrt_lower : 1 ≤ √(1-δ) * Real.exp δ := by
  have hd := h.pos
  have he : 0 ≤ 1-δ := by linarith only [h.half]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.sqrt_nonneg _))
  rw [← sq_le_sq₀ zero_le_one (by positivity), mul_pow, Real.sq_sqrt he]
  have hl : 0 ≤ 1-δ-δ^2 := by nlinarith only [hd, h.half]
  linarith only [mul_nonneg hd.le hl]

theorem count {M : ℕ} (hM : (M:ℝ) ≤ C^2) : δ*M ≤ 1 :=
  (mul_le_mul_of_nonneg_left hM h.pos.le).trans h.budget

end Scale

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
