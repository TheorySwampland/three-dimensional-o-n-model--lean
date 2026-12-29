module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At this logarithmic endpoint the quarter power of the side count
combines with the three-quarter power of the path length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

theorem journal_length (hn : 10 ≤ n) :
    0 < -log (1-turn n) ∧ -log (1-turn n) ≤ 2 * turn n ∧ 2 * turn n ≤ 1 := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hp := turn_pos (by omega : 0 < n)
  have ha : turn n ≤ 1/2 := by
    rw [turn,div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith only [hn',pi_lt_four]
  have hu : 0 < 1-turn n := by linarith
  have ht : 1/(1-turn n) ≤ 1 + 2*turn n := by
    rw [div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  rw [one_div] at ht
  exact ⟨neg_pos.mpr (log_neg hu (sub_lt_self _ hp)),
    by linarith only [ht,one_sub_inv_le_log_of_pos hu],by linarith only [ha]⟩

theorem journal_price (hn : 10 ≤ n) (hL : 0 < L) (hd : L ≤ 2*turn n) :
    (n:ℝ)^(1/4:ℝ) * L^(3/4:ℝ) ≤ ((2*π)^(1/4:ℝ) * √2) * √(turn n) := by
  have hp := turn_pos (by omega : 0 < n)
  have he : (n:ℝ)*L ≤ 2*π := by
    have hu := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
    rw [mul_left_comm,turn_mul (by omega : 0 < n)] at hu
    exact hu
  have hs := mul_le_mul (rpow_le_rpow (by positivity : 0 ≤ (n:ℝ) * L) he
    (by norm_num : (0:ℝ) ≤ 1/4)) (sqrt_le_sqrt hd) (sqrt_nonneg _) (by positivity)
  rw [mul_rpow (Nat.cast_nonneg _) hL.le,sqrt_mul zero_le_two,← mul_assoc,mul_assoc
    ((n:ℝ)^(1/4:ℝ)),sqrt_eq_rpow,← rpow_add hL,
    show (1/4:ℝ) + 1/2 = 3/4 by norm_num] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
