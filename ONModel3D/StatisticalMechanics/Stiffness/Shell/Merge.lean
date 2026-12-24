module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Replace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The expectation of a product of small powers of random variables with bounded
high moments and of a power 19/20 of a variable with a small mean. The Hölder
inequality for the probability in continuity/scalar-variance/shell.md (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem rpow_le_add (x : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : x ^ a ≤ 1 + x ^ b := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ha).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h).trans le_add_self

variable [IsProbabilityMeasure μ] {h p s z : Ω → ℝ≥0∞} {A H L Z : ℝ≥0∞}

/-- The square of a mean against a variable with a bounded high moment. -/
theorem lintegral_mean_load (hp : AEMeasurable p μ) (hh : AEMeasurable h μ)
    (hA : ∫⁻ ω, p ω ^ (4:ℝ) ∂μ ≤ A) (hH : ∫⁻ ω, h ω ^ (46:ℝ) ∂μ ≤ H) :
    ∫⁻ ω, p ω ^ (2:ℝ) * h ω ∂μ ≤ A ^ (1/2 : ℝ) * (1 + H) ^ (1/2 : ℝ) := by
  have h1 (ω : Ω) : p ω ^ (2:ℝ) * h ω = (p ω ^ (4:ℝ)) ^ (1/2 : ℝ) * (h ω ^ (2:ℝ)) ^ (1/2 : ℝ) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  simp only [h1]
  refine (ENNReal.lintegral_mul_norm_pow_le (hp.pow_const _) (hh.pow_const _) (by norm_num)
    (by norm_num) (by norm_num)).trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  refine (lintegral_mono fun ω => rpow_le_add (h ω) zero_le_two (by norm_num : (2:ℝ) ≤ 46)).trans ?_
  rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl hH

/-- The four factors of the centred part. -/
theorem lintegral_blend (hp : AEMeasurable p μ) (hh : AEMeasurable h μ) (hs : AEMeasurable s μ)
    (hz : AEMeasurable z μ) (hA : ∫⁻ ω, p ω ^ (4:ℝ) ∂μ ≤ A) (hH : ∫⁻ ω, h ω ^ (46:ℝ) ∂μ ≤ H)
    (hL : ∫⁻ ω, s ω ∂μ ≤ L) (hZ : ∫⁻ ω, z ω ^ (2:ℝ) ∂μ ≤ Z) :
    ∫⁻ ω, h ω ^ (17/30 : ℝ) * (p ω ^ (1/10 : ℝ) * (s ω * z ω ^ (1/57 : ℝ)) ^ (19/20 : ℝ)) ∂μ ≤
      L ^ (19/20 : ℝ) * (A ^ (1/2 : ℝ) * (1 + H + (1 + Z)) ^ (1/2 : ℝ)) ^ (1/20 : ℝ) := by
  let G (ω : Ω) : ℝ≥0∞ := (h ω ^ (34/3 : ℝ) * z ω ^ (1/3 : ℝ)) ^ (2:ℝ)
  have hG : AEMeasurable G μ := ((hh.pow_const _).mul (hz.pow_const _)).pow_const _
  have h1 (ω : Ω) : h ω ^ (17/30 : ℝ) * (p ω ^ (1/10 : ℝ) * (s ω * z ω ^ (1/57 : ℝ)) ^ (19/20 : ℝ)) =
      s ω ^ (19/20 : ℝ) * (p ω ^ (2:ℝ) * G ω ^ (1/2 : ℝ)) ^ (1/20 : ℝ) := by
    simp only [G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [← ENNReal.rpow_mul]
    norm_num
    ring
  simp only [h1]
  refine (ENNReal.lintegral_mul_norm_pow_le hs ((hp.pow_const _).mul (hG.pow_const _)) (by norm_num)
    (by norm_num) (by norm_num)).trans (mul_le_mul' (ENNReal.rpow_le_rpow hL (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  have h2 (ω : Ω) : p ω ^ (2:ℝ) * G ω ^ (1/2 : ℝ) =
      (p ω ^ (4:ℝ)) ^ (1/2 : ℝ) * G ω ^ (1/2 : ℝ) := by
    congr 1
    rw [← ENNReal.rpow_mul]
    norm_num
  refine (le_of_eq (lintegral_congr h2)).trans ?_
  refine (ENNReal.lintegral_mul_norm_pow_le (hp.pow_const _) hG (by norm_num) (by norm_num)
    (by norm_num)).trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  have h3 (ω : Ω) : G ω ≤ 1 + h ω ^ (46:ℝ) + (1 + z ω ^ (2:ℝ)) := by
    have h4 : G ω ≤ h ω ^ (136/3 : ℝ) + z ω ^ (4/3 : ℝ) := by
      have h5 := mul_le_squares (h ω ^ (68/3 : ℝ)) (z ω ^ (2/3 : ℝ))
      simp only [G]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h5
      convert h5 using 3 <;> norm_num
    exact h4.trans (add_le_add (rpow_le_add _ (by norm_num) (by norm_num))
      (rpow_le_add _ (by norm_num) (by norm_num)))
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_add_left' ((hh.pow_const _).const_add _), lintegral_add_left' aemeasurable_const,
    lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add (add_le_add le_rfl hH) (add_le_add le_rfl hZ)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
