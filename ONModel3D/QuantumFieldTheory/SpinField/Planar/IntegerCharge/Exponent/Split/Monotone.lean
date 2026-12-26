module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At tilt eleven quarters the two smoothed histories differ from
their raw values by bounded amounts. The one-sided comparison of
their difference therefore controls every pair of dyadic rates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision
open Growth.History (smooth smooth_le_iff le_smooth density charge)

theorem mono {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Magnetic ν S z μ Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : ℕ, i ≤ j → rate ν j ≤ C * rate ν i := by
  obtain ⟨D,hD,hd⟩ := h.mass _ (show 0 < 11/4 - 2*Δ by linarith only [h.small])
  obtain ⟨K,hK,hk⟩ := h.wide
  obtain ⟨C,hC,hc⟩ := Growth.History.ratio h.free (ρ := 11/4) (by norm_num) (by norm_num)
  have hp := zero_lt_one.trans_le hK
  have hs (j : ℕ) : smooth (density ν) (11/4) j ≤ D + density ν j := by
    refine smooth_le_iff.mpr fun i hi => ?_
    unfold density
    linarith only [(abs_le.mp (hd i j hi)).1]
  have ht (i : ℕ) : smooth (charge ν) (11/4) i ≤ Real.logb 2 K + charge ν i := by
    refine smooth_le_iff.mpr fun k hi => ?_
    unfold charge
    linarith only [Long.Range.regular_log (Qualification.amplitude_pos h.free) hp (hk i) hi]
  refine ⟨K * (2:ℝ)^(D+C),
    one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow one_le_two (by positivity)),?_⟩
  intro i j hij
  apply (Real.logb_le_logb one_lt_two (rate_pos h.free j)
    (mul_pos (by positivity) (rate_pos h.free i))).mp
  rw [Real.logb_mul (by positivity) (rate_pos h.free i).ne',
    Real.logb_mul hp.ne' (by positivity), Real.logb_rpow two_pos (by norm_num),
    rate_log h.free, rate_log h.free]
  have hr := hc i j hij
  unfold Growth.History.loss at hr
  unfold Log.excess
  linarith only [hr, hs j, ht i, le_smooth (density ν) (11/4) i, le_smooth (charge ν) (11/4) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
