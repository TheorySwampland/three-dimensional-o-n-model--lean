module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Penalty
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A short transit forces a large exponential reading. The cost
of an arbitrarily prescribed inverse power is a fixed number of
halving steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory
open NonGaussian.Relative (Clock)

variable {Ω : Type} [MeasurableSpace Ω] {A t G P N η : ℝ} {k n : ℕ}

theorem lower_tail (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω) (U : Finset Site)
    (ht : 0 ≤ t) (ha : t*A ≤ 1) :
    μ.real {h | F.spent U h < A} ≤ Real.exp 1 * laplace μ F U t := by
  rw [← inv_mul_le_iff₀ (Real.exp_pos _),← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (weight_pos ..).le)
      (weight_integrable μ F U ht) _)
  exact fun h hh => Real.exp_le_exp.mpr
    (neg_le_neg ((mul_le_mul_of_nonneg_left (le_of_lt hh) ht).trans ha))

theorem power_tail (hg : 0 ≤ G) (hn : 1 ≤ N) (he : N^(η/16) = P)
    (hk : (k:ℝ) ≤ η/16 * n)
    (hp : 3 * Real.exp 1 * (((n+1:ℕ):ℝ)+1) ≤ P) :
    Real.exp 1 * (((((n+1:ℕ):ℝ)+1) * G) / P^(n+1)) ≤ (1/N^k * G)/3 := by
  have hN := zero_lt_one.trans_le hn
  have hP : 0 < P := he ▸ Real.rpow_pos_of_pos hN _
  have h : (N:ℝ)^k ≤ P^n := by
    rw [← he,← Real.rpow_mul_natCast hN.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn hk
  have hh := mul_le_mul hp h (by positivity) hP.le
  rw [pow_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
