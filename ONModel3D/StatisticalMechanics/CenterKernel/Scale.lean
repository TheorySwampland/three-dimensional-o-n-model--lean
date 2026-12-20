module

public import ONModel3D.StatisticalMechanics.CenterKernel.Truncate
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Length and cutoff estimates on the integer interval from one eighth
to one quarter of the scale, center-kernel/rigid.md, lines 12–26, and
center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter

theorem eventually_scale {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, 1 ≤ (L:ℝ) ∧ 4 * Real.sqrt (2*(L:ℝ)) ≤ δ^4 * ((L:ℝ)/8) ∧
      L/8 ≥ 1 ∧ L/4+1 ≤ L ∧ (L:ℝ)/16 ≤ ((L/4 - L/8 : ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2048 / δ^8)] with L hL h
  refine ⟨by exact_mod_cast (show 1 ≤ L by omega), ?_, by omega, by omega, ?_⟩
  · have h₁ := (div_le_iff₀ (by positivity : 0 < δ^8)).mp h
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) L)]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show L ≤ (L/4 - L/8) * 16 by omega)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
