module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One cutoff for all intervals of length at least a positive power
of the scale, center-kernel/latent.md, line 63, and rigid.md, lines 85–90. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter

theorem eventually_long {δ β ε : ℝ} (hd : 0 < δ) (hb : 0 < β) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, let T := ε * Real.log (2*L)/2
    0 < T ∧ ∀ n d : ℝ, (L:ℝ)^ε ≤ n →
      δ^4/4*(n-1) ≤ 4*β*d/T + 32*Real.exp T/δ^2 →
        δ^4 * ε / (128*β) * n * Real.log (2*L) ≤ d := by
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun L : ℕ => (L:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ),
    (ht ε he).eventually_ge_atTop 2,
    (ht (ε/2) (half_pos he)).eventually_ge_atTop (512 * (2:ℝ)^(ε/2) / δ^6)]
      with L hL h₂ h₁
  have hl : 0 < (L:ℝ) := zero_lt_one.trans hL
  have hlog : 0 < Real.log (2*L) := Real.log_pos (by linarith only [hL])
  have hT : 0 < ε * Real.log (2*L)/2 := by positivity
  have hs : 32 * Real.exp (ε * Real.log (2*L)/2) / δ^2 ≤ δ^4 * (L:ℝ)^ε / 16 := by
    have hx : (L:ℝ)^ε = (L:ℝ)^(ε/2) * (L:ℝ)^(ε/2) := by
      rw [← Real.rpow_add hl, add_halves]
    rw [show ε * Real.log (2*L)/2 = Real.log (2*L) * (ε/2) by ring,
      ← Real.rpow_def_of_pos (by positivity), Real.mul_rpow (by positivity) hl.le, hx,
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hl.le (ε/2))]
  refine ⟨hT, fun n d hn h => ?_⟩
  have hn' : 2 ≤ n := h₂.trans hn
  have hu : δ^4 * n / 16 ≤ 4*β*d / (ε * Real.log (2*L)/2) := by
    linarith only [h, hs, mul_le_mul_of_nonneg_left hn (pow_nonneg hd.le 4),
      mul_le_mul_of_nonneg_left hn' (pow_nonneg hd.le 4)]
  rw [le_div_iff₀ hT] at hu
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hu]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
