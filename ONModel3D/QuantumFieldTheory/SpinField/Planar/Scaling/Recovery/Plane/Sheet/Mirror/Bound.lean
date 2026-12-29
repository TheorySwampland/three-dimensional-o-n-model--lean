module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Reflection Cauchy–Schwarz on both closed sides of every coordinate
plane under the actual critical free law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper)
open scoped ComplexConjugate Real

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {j : Fin 3} {m : ℤ} {F Z : Ω → ℂ}

theorem reflected_square (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hZ : MemLp Z 2 ν.toMeasure) (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    (∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure) =
      ((∫ σ, ‖mean ν j m Z σ‖^2 ∂ν.toMeasure : ℝ) : ℂ) := by
  let P := mean ν j m Z
  let B : Ω → ℂ := fun σ => conj (Z (reflection j m σ))
  have hR := hZ.comp_measurePreserving (reflection_preserving hν j m)
  have hB : MemLp B 2 ν.toMeasure :=
    hR.continuousLinearMap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hBm : Measurable[observed 2 (half b j m)] B :=
    Complex.continuous_conj.measurable.comp (reflection_read hZm)
  have hP : MemLp P 2 ν.toMeasure := hZ.condExp one_le_two
  have hPm : StronglyMeasurable[observed 2 (level j m)] P := stronglyMeasurable_condExp
  have he : ν.toMeasure[B | observed 2 (level j m)] =ᵐ[ν.toMeasure] fun σ => conj (P σ) := by
    refine (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_condExp_comm (m := observed 2 (level j m))
      (hR.integrable one_le_two)).symm).trans ?_
    filter_upwards [mean_reflection hν (j := j) (m := m) (hZ.integrable one_le_two)] with σ hσ
    exact congrArg conj hσ
  calc
    _ = ∫ σ, B σ * Z σ ∂ν.toMeasure := by simp only [B,mul_comm]
    _ = ∫ σ, B σ * P σ ∂ν.toMeasure := integral_mean hν hB hBm hZ hZm
    _ = ∫ σ, conj (P σ) * P σ ∂ν.toMeasure := by
      refine (integral_condExp (observed_le 2 (level j m))).symm.trans (integral_congr_ae ?_)
      refine (condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
        hPm (hB.integrable_mul hP) (hB.integrable one_le_two)).trans ?_
      filter_upwards [he] with σ hσ
      exact congrArg (· * P σ) hσ
    _ = _ := by
      rw [← integral_complex_ofReal (f := fun σ => ‖P σ‖^2)]
      exact integral_congr_ae (.of_forall fun σ => by
        simpa only [← Complex.ofReal_pow] using Complex.conj_mul' (P σ))

private theorem integral_product_sq (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤
      (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) * (∫ σ, ‖Z σ‖^2 ∂ν.toMeasure) := by
  have hf : MemLp F (ENNReal.ofReal 2) ν.toMeasure := by simpa using hF
  have hz : MemLp Z (ENNReal.ofReal 2) ν.toMeasure := by simpa using hZ
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hz
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h₁ : ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖ ≤ ∫ σ, ‖F σ‖ * ‖Z σ‖ ∂ν.toMeasure := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun σ => F σ * Z σ)
  refine (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Only the ordinary second moment is needed on the test's side.
The other moment is the reflection square of the opposite-side reading. -/
theorem cauchy_half (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable[observed 2 (half b j m)] F)
    (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤ (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) *
      ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ := by
  rw [integral_mean hν hF hFm hZ hZm, reflected_square hν hZ hZm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_product_sq hF (hZ.condExp one_le_two)

theorem cauchy (hν : IsFreeBoundaryState betaChi ν)
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable[observed 2 (upper j m)] F)
    (hZm : Measurable[observed 2 (lower j m)] Z) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤ (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) *
      ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ :=
  cauchy_half hν (b := true) hF hZ hFm hZm

theorem cauchy_swap (hν : IsFreeBoundaryState betaChi ν)
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable[observed 2 (lower j m)] F)
    (hZm : Measurable[observed 2 (upper j m)] Z) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤ (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) *
      ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ :=
  cauchy_half hν (b := false) hF hZ hFm hZm

theorem cauchy_of_dependsOn (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable F) (hZm : Measurable Z)
    (hFd : DependsOn F (half b j m)) (hZd : DependsOn Z (half (!b) j m)) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖^2 ≤ (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) *
      ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ :=
  cauchy_half hν hF hZ (measurable_observed hFm hFd) (measurable_observed hZm hZd)

theorem norm_le_of_reflected_le_one (hν : IsFreeBoundaryState betaChi ν) {b : Bool}
    (hF : MemLp F 2 ν.toMeasure) (hZ : MemLp Z 2 ν.toMeasure)
    (hFm : Measurable[observed 2 (half b j m)] F)
    (hZm : Measurable[observed 2 (half (!b) j m)] Z)
    (hunit : ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂ν.toMeasure‖ ≤ 1) :
    ‖∫ σ, F σ * Z σ ∂ν.toMeasure‖ ≤ √(∫ σ, ‖F σ‖^2 ∂ν.toMeasure) := by
  apply Real.le_sqrt_of_sq_le
  exact (cauchy_half hν hF hZ hFm hZm).trans
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) hunit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
