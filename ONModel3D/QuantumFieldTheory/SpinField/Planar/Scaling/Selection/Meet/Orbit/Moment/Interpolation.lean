module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity

/-! Cauchy--Schwarz separates one factor carrying the spectral estimate
from the remaining factors, which only need the Markov bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem nat_power {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm f p μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (p : ℝ≥0)) (by positivity) hf

private theorem cauchy {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm f (↑(p+1 : ℕ)) μ ^ (p+1) ≤
      eLpNorm f 2 μ * eLpNorm f (↑(2*p : ℕ)) μ ^ p := by
  rw [nat_power hf (Nat.succ_pos p)]
  have hm : AEMeasurable (fun x => ‖f x‖ₑ ^ p) μ := hf.eNorm.pow_const _
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := 2) (q := 2) (r := 1) hf.eNorm.aestronglyMeasurable hm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.eNorm.mul hm).aestronglyMeasurable, eLpNorm_eNorm f hf] at h
  have hpow : eLpNorm (fun x => ‖f x‖ₑ ^ p) 2 μ =
      eLpNorm f (↑(2*p : ℕ)) μ ^ p := by
    simpa only [ENNReal.rpow_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
      using eLpNorm_eNorm_rpow (p := 2) f hf (show 0 < (p:ℝ) by positivity)
  rw [hpow] at h
  simpa only [Pi.mul_apply, eNorm_eq_self, pow_succ'] using h

variable [IsProbabilityMeasure μ]

theorem interpolate {f : X → ℝ} {p : ℕ} (hp : 2 ≤ p) (hf : MemLp f (↑(2*p : ℕ)) μ) :
    lpNorm f p μ ^ p ≤ lpNorm f 2 μ * lpNorm f (↑(2*p : ℕ)) μ ^ (p-1) := by
  obtain _|p := p
  · omega
  have h := cauchy hf.aestronglyMeasurable (show 0 < p by omega)
  have hq : (↑(2*p : ℕ) : ℝ≥0∞) ≤ ↑(2*(p+1) : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_succ p)
  have hr : (2 : ℝ≥0∞) ≤ ↑(2*(p+1) : ℕ) := by
    exact_mod_cast (show 2 ≤ 2*(p+1) by omega)
  have hb := h.trans (mul_le_mul_right
    (pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := μ) hq) p) _)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (hf.mono_exponent hr).ne
    (ENNReal.pow_ne_top hf.ne)) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, Nat.add_sub_cancel, toReal_eLpNorm] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
