module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rapid
import Mathlib.Tactic.Positivity

/-! The actual omitted domain contains the full dyadic box of the current level. A window of depth at most one eighth of this level leaves an exponential factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Filter Real

variable {n N : ℕ}

theorem window_size (n : ℕ) : 1 ≤ Translation.radius n :=
  one_le_pow₀ (by decide : (1:ℕ) ≤ 2)

theorem window_threshold (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 8*n ≤ N →
      L*(Translation.radius n:ℝ) ≤ (Translation.radius N:ℝ) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt L (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2*k)] with N hN n hn
  unfold Translation.radius
  push_cast
  refine (mul_le_mul_of_nonneg_right hk.le (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem window_ratio (hn : 8*n ≤ N) :
    (Translation.radius n:ℝ)^4/(Translation.radius N:ℝ)^3 ≤ exp (-log 2 * N) := by
  unfold Translation.radius
  push_cast
  rw [neg_mul,mul_comm (log 2),exp_neg,exp_natCast_mul,exp_log (by norm_num),
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
