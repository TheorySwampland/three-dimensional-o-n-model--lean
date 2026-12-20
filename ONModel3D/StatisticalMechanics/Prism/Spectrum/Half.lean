module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The critical logarithmic rate for the half-length window in
ising-ii/prism/sampling.md, lines 102–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter

theorem tendsto_half_rate {q : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => q n / (n : ℝ) - 2 * Real.log (n : ℝ)) atTop atBot) :
    Tendsto (fun n : ℕ =>
      q n / ((n : ℝ) - 1) - 2 * Real.log ((n / 2 : ℕ) : ℝ)) atTop atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [eventually_ge_atTop 4, h.eventually (eventually_le_atBot 0),
    h.eventually (eventually_le_atBot (b - 2 - 2 * Real.log 3))] with n hn hneg hq
  change q n / (n : ℝ) - 2 * Real.log (n : ℝ) ≤ 0 at hneg
  change q n / (n : ℝ) - 2 * Real.log (n : ℝ) ≤ b - 2 - 2 * Real.log 3 at hq
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := zero_lt_one.trans hn'
  have hden : q n / ((n : ℝ) - 1) ≤ q n / (n : ℝ) + 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hn')).mpr
    linarith only [div_mul_cancel₀ (q n) hp.ne', hneg, Real.log_le_sub_one_of_pos hp]
  have hr : 0 < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  have hlog := Real.log_le_log hp hle
  rw [Real.log_mul (by norm_num) hr.ne'] at hlog
  linarith only [hden, hq, hlog]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
