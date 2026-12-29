module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Iteration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean
import Mathlib.Tactic.Linarith

/-! Replace a bounded exterior test by a fourth-moment bounded
reading at a cost controlled by the two inner second moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction
open Trim (clip)
open Posterior (clip_error_sq clip_test)

local notation "Ω" => SpinConfiguration 2

private theorem error {M : ℝ} (hM : 0 < M) (x y z : ℝ) :
    |(x-y)*z - (x-y)*clip M z| ≤ (x^2 + y^2 + z^4)/M := by
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (clip_error_sq hM z) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hM.le
  have h : 0 ≤ (|x-y| - 2*z^2)^2 := sq_nonneg _
  rw [sub_sq,sq_abs] at h
  nlinarith only [h,sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

private theorem finite {μ : ProbabilityMeasure Ω} {Z : Ω → ℝ} (hZ : Continuous Z) :
    Integrable Z μ.toMeasure :=
  hZ.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem accurate.moment {μ : ProbabilityMeasure Ω} {X f Z : Ω → ℝ} {M ε J K L : ℝ}
    {B : Finset Site} (h : accurate μ B X f ε)
    (hX : Continuous X) (hf : Continuous f) (hZ : Continuous Z)
    (hs : DependsOn Z (B : Set Site)) (hM : 0 < M)
    (h₁ : (∫ σ, X σ ^ 2 ∂μ.toMeasure) ≤ J)
    (h₂ : (∫ σ, f σ ^ 2 ∂μ.toMeasure) ≤ K)
    (h₃ : (∫ σ, Z σ ^ 4 ∂μ.toMeasure) ≤ L) :
    |(∫ σ, X σ * Z σ ∂μ.toMeasure) - ∫ σ, f σ * Z σ ∂μ.toMeasure| ≤
      ε*M + (J+K+L)/M := by
  let Y := fun σ => clip M (Z σ)
  have hy : Continuous Y := continuous_const.min (continuous_const.max hZ)
  have ht : Test (fun σ => Y σ / M) 1 := by
    refine ⟨(hy.div_const M).measurable,fun σ => ?_⟩
    rw [abs_div,abs_of_pos hM,div_le_one hM]
    exact (clip_test hM.le).2 _
  have ha := h _ ht (fun _ _ he => congrArg (fun z => clip M z / M) (hs he))
  simp only [← mul_div_assoc,integral_div,abs_div,abs_of_pos hM,div_le_iff₀ hM] at ha
  have hx := hX.sub hf
  have htail :
      |(∫ σ, (X σ - f σ)*Z σ ∂μ.toMeasure) -
        ∫ σ, (X σ - f σ)*Y σ ∂μ.toMeasure| ≤ (J+K+L)/M := by
    have h₄ := finite (μ := μ) (hx.mul hZ)
    have h₅ := finite (μ := μ) (hx.mul hy)
    have h₆ := finite (μ := μ) (hX.pow 2)
    have h₇ := finite (μ := μ) (hf.pow 2)
    have h₈ := finite (μ := μ) (hZ.pow 4)
    erw [← integral_sub h₄ h₅]
    refine (abs_integral_le_integral_abs ..).trans ?_
    refine (integral_mono (h₄.sub h₅).abs (((h₆.add h₇).add h₈).div_const M)
      (fun σ => error hM (X σ) (f σ) (Z σ))).trans ?_
    erw [integral_div,integral_add (h₆.add h₇) h₈,integral_add h₆ h₇]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add h₁ h₂) h₃) hM.le
  erw [← integral_sub (finite (μ := μ) (hX.mul hZ)) (finite (μ := μ) (hf.mul hZ))]
  simp only [Pi.mul_apply,← sub_mul]
  rw [add_comm]
  refine le_trans ?_ (add_le_add htail ha)
  simpa only [sub_zero] using abs_sub_le (∫ σ, (X σ - f σ)*Z σ ∂μ.toMeasure)
    (∫ σ, (X σ - f σ)*Y σ ∂μ.toMeasure) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
