module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transfer a position derivative from the compact product test to a
separated kernel. This is the local integration-by-parts argument of Ising III,
WardCharge/Parts, applied on both the pair and the triple configuration spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] {F φ : E → ℝ}

theorem continuous_weight (hφ : Continuous φ) (hF : ∀ x ∈ tsupport φ, ContinuousAt F x) :
    Continuous (fun x => F x * φ x) :=
  continuous_of_tsupport fun x hx =>
    (hF x (tsupport_mul_subset_right hx)).mul hφ.continuousAt

variable [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem integrable_weight (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : ∀ x ∈ tsupport φ, ContinuousAt F x) :
    Integrable (fun x => F x * φ x) :=
  (continuous_weight hφ hF).integrable_of_hasCompactSupport hc.mul_left

theorem transpose_integrable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hF : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ F x) :
    Integrable (fun x => F x * fderiv ℝ φ x v) ∧
      Integrable (fun x => fderiv ℝ F x v * φ x) ∧
      (∫ x, F x * fderiv ℝ φ x v) = -∫ x, fderiv ℝ F x v * φ x := by
  have hl : Integrable (fun x => F x * fderiv ℝ φ x v) :=
    integrable_weight ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) fun x hx =>
        (hF x (tsupport_fderiv_apply_subset ℝ v hx)).continuousAt
  have hr : Integrable (fun x => fderiv ℝ F x v * φ x) :=
    integrable_weight hφ.continuous hc fun x hx =>
      ((hF x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  refine ⟨hl, hr, ?_⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hr hl
    (integrable_weight hφ.continuous hc fun x hx => (hF x hx).continuousAt)
    (fun x hx => (hF x hx).differentiableAt (by simp)) (fun x _ => hφ.differentiable (by simp) x)

theorem transpose_derivative [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hF : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ F x) :
    (∫ x, F x * fderiv ℝ φ x v) = -∫ x, fderiv ℝ F x v * φ x :=
  (transpose_integrable v hφ hc hF).2.2

theorem weighted_integral_pos (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : ∀ x ∈ tsupport φ, ContinuousAt F x) (hp : ∀ x ∈ tsupport φ, 0 < F x)
    (hn : ∀ x, 0 ≤ φ x) {x₀ : E} (h₀ : φ x₀ ≠ 0) :
    0 < ∫ x, F x * φ x := by
  have hnn : 0 ≤ (fun x => F x * φ x) := by
    intro x
    by_cases h : x ∈ tsupport φ
    · exact mul_nonneg (hp x h).le (hn x)
    · simp [image_eq_zero_of_notMem_tsupport h]
  exact (continuous_weight hφ hF).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc.mul_left hnn (mul_ne_zero (hp x₀ (subset_tsupport _ h₀)).ne' h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
