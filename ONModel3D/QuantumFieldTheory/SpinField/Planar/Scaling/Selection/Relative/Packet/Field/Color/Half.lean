module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The square of the half-order integral is a power of a
single norm. On a probability space the preceding integer norm
therefore controls it even for odd moment orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ} {x : Ω → ℝ}

theorem moment_eq (hp : 0 < p) (hx : ∀ ω, 0 ≤ x ω) (hm : AEStronglyMeasurable x μ) :
    (∫ ω, x ω ^ p ∂μ) = lpNorm x p μ ^ p := by
  have hn : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hn (by simp) hm,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (hx _)]
  exact (Real.rpow_inv_natCast_pow (integral_nonneg fun ω => pow_nonneg (hx ω) p) hp.ne').symm

theorem root_eq (hp : 0 < p) (hx : ∀ ω, 0 ≤ x ω) (hm : AEStronglyMeasurable x μ) :
    (∫ ω, Real.sqrt (x ω ^ p) ∂μ)^2 = lpNorm x (ENNReal.ofReal ((p:ℝ)/2)) μ ^ p := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hh : 0 < (p:ℝ)/2 := half_pos hp'
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hh).ne' (by simp) hm,
    ENNReal.toReal_ofReal hh.le]
  have h (ω : Ω) : ‖x ω‖ ^ ((p:ℝ)/2) = Real.sqrt (x ω ^ p) := by
    rw [Real.norm_of_nonneg (hx ω),Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (hx ω),mul_one_div]
  simp_rw [h]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => Real.sqrt_nonneg _),
    show ((p:ℝ)/2)⁻¹ * p = 2 by field_simp,Real.rpow_two]

theorem half_moment [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hx : ∀ ω, 0 ≤ x ω)
    (hm : MemLp x ↑(p-1:ℕ) μ) :
    (∫ ω, Real.sqrt (x ω ^ p) ∂μ)^2 ≤ lpNorm x ↑(p-1:ℕ) μ ^ p := by
  have ht : ENNReal.ofReal ((p:ℝ)/2) ≤ ↑(p-1:ℕ) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    linarith only [show (2:ℝ) ≤ p by exact_mod_cast hp]
  rw [root_eq (by omega : 0 < p) hx hm.aestronglyMeasurable]
  exact pow_le_pow_left₀ lpNorm_nonneg
    (ENNReal.toReal_mono hm.ne (eLpNorm_le_eLpNorm_of_exponent_le ht)) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color
end
