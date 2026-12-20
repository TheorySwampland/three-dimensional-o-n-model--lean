module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Set the cutoff by the number of consecutive layer pairs, uniformly
over all sufficiently long intervals in center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter

theorem length_bound {δ β : ℝ} (hd : 0 < δ) (hb : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log (n:ℝ)/2 ∧ ∀ d : ℝ,
      (4 * δ^4 * n ≤ (4 * β * d) / (Real.log n/2) + 4 * Real.exp (Real.log n/2)) →
      (δ^4/(4*β)) * n * Real.log n ≤ d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / δ^8)] with n hn hδ
  have ht := half_pos (Real.log_pos hn)
  refine ⟨ht, fun d h => ?_⟩
  have hs : Real.exp (Real.log n/2) ≤ δ^4 * n / 2 := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < δ^8)).mp hδ
    have hn' : 0 < (n : ℝ) := zero_lt_one.trans hn
    rw [← Real.log_sqrt hn'.le, Real.exp_log (Real.sqrt_pos.mpr hn'),
      ← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt hn'.le]
    linarith only [mul_le_mul_of_nonneg_right h₁ hn'.le]
  have he : 2 * δ^4 * n ≤ (4 * β * d) / (Real.log n/2) := by linarith only [h, hs]
  rw [le_div_iff₀ ht] at he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
