module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Lock
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Error per unit area for the source rectangle [1/w, w²]², with the
single-site locking error at its upper endpoint. See os/vector/bridge.md,
lines 40–48, and ising-ii/center.md, lines 29–49. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

variable {N : ℕ+}

def price (j : Fin N) (β : ℝ) (w : ℕ) : ℝ :=
  4 * (288 * β / (w : ℝ) * (Real.log ((w : ℝ)^2) - Real.log (1 / (w : ℝ)))^2 +
    64 * (1 / (w : ℝ) + 1 / (w : ℝ))) +
    12 * (6 * β) * 64 * (Real.exp (2 * (6 * β)) * lock j ((w : ℝ)^2))

theorem price_nonneg (j : Fin N) {β : ℝ} (hβ : 0 ≤ β) (w : ℕ) : 0 ≤ price j β w := by
  have hl := lock_nonneg j ((w : ℝ)^2)
  unfold price
  positivity

theorem tendsto_price (j : Fin N) (β : ℝ) : Tendsto (price j β) atTop (𝓝 0) := by
  have hn : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hn
  have hd : Tendsto (fun w : ℕ => 288 * β / (w : ℝ) *
      (Real.log ((w : ℝ)^2) - Real.log (1 / (w : ℝ)))^2) atTop (𝓝 0) := by
    have h := hl.const_mul (288 * β * 9)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_def, id_eq, Real.log_pow, Nat.cast_ofNat, one_div, Real.log_inv]
    ring
  have hi := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hs := (tendsto_lock j).comp ((tendsto_pow_atTop (n := 2) (by decide)).comp hn)
  unfold price
  simpa only [Function.comp_def, mul_zero, add_zero] using
    ((hd.add ((hi.add hi).const_mul 64)).const_mul 4).add
      ((hs.const_mul (Real.exp (2 * (6 * β)))).const_mul (12 * (6 * β) * 64))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
