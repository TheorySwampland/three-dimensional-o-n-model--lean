module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A bounded total variation distance gains all exponents just above
two from its quadratic estimate. The factor is independent of the alphabet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open MeasureTheory Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℝ} {R q : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem power_norm (hd : AEStronglyMeasurable d μ) {p : ℝ} (hp : 0 < p) :
    lpNorm d (ENNReal.ofReal p) μ = (∫ ω, ‖d ω‖ ^ p ∂μ) ^ (1/p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' (by simp) hd,
    ENNReal.toReal_ofReal hp.le,one_div]

theorem interpolate_variation (hd : AEStronglyMeasurable d μ) (hd₂ : ∀ᵐ ω ∂μ, ‖d ω‖ ≤ 2)
    (hR : lpNorm d 2 μ ≤ R) (hq : 1 ≤ q) :
    lpNorm d (ENNReal.ofReal (2*q)) μ ≤ 2 * R ^ (1/q) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < 2*q := mul_pos two_pos hq₀
  have hR₀ : 0 ≤ R := lpNorm_nonneg.trans hR
  have hdLp (p : ℝ≥0∞) : MemLp d p μ := MemLp.of_bound hd 2 hd₂
  have hInt (p : ℝ) (hp : 0 < p) : Integrable (fun ω => ‖d ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      (hdLp (ENNReal.ofReal p)).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' (by simp)
  have hI : 0 ≤ ∫ ω, ‖d ω‖ ^ (2:ℝ) ∂μ := integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hI' : (∫ ω, ‖d ω‖ ^ (2:ℝ) ∂μ) ≤ R ^ 2 := by
    have h₂ : (∫ ω, ‖d ω‖ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) ≤ R := by
      rw [← power_norm hd two_pos]
      simpa using hR
    have hs := pow_le_pow_left₀ (rpow_nonneg hI _) h₂ 2
    rw [← rpow_mul_natCast hI] at hs
    norm_num at hs
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hs
  have hdiff : 0 ≤ 2*q-2 := by linarith only [hq]
  have hbound : (∫ ω, ‖d ω‖ ^ (2*q) ∂μ) ≤ (2:ℝ) ^ (2*q) * R ^ 2 := by
    refine (integral_mono_ae (hInt _ hp) ((hInt _ two_pos).const_mul ((2:ℝ) ^ (2*q))) ?_).trans ?_
    · filter_upwards [hd₂] with ω hω
      calc
        ‖d ω‖ ^ (2*q) = ‖d ω‖ ^ (2*q-2) * ‖d ω‖ ^ (2:ℝ) := by
          rw [← rpow_add_of_nonneg (norm_nonneg _) hdiff two_pos.le,sub_add_cancel]
        _ ≤ (2:ℝ) ^ (2*q) * ‖d ω‖ ^ (2:ℝ) :=
          mul_le_mul_of_nonneg_right ((rpow_le_rpow (norm_nonneg _) hω hdiff).trans
            (rpow_le_rpow_of_exponent_le one_le_two (sub_le_self _ two_pos.le)))
            (rpow_nonneg (norm_nonneg _) _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI' (rpow_nonneg two_pos.le _)
  rw [power_norm hd hp]
  refine (rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) hbound
    (one_div_pos.mpr hp).le).trans_eq ?_
  rw [mul_rpow (rpow_nonneg two_pos.le _) (sq_nonneg _),← rpow_mul two_pos.le,
    ← rpow_natCast_mul hR₀,show 2*q*(1/(2*q)) = 1 by field_simp,
    show (↑(2:ℕ):ℝ)*(1/(2*q)) = 1/q by norm_num; field_simp,rpow_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
