module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FinitePosterior
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! Prediction by a finite record, longitudinal-zero/proof.md, lines 99–112.
Completing the square uses the mass times the conditional mean, so a record
of zero mass contributes zero without a strict positivity hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)

def predictionError (p : Ω → I → ℝ) (A : Ω → ℝ) (a : I → ℝ) : ℝ :=
  ∑ i, ∫ x, p x i * (A x - a i)^2 ∂μ

theorem predictionError_nonneg {p : Ω → I → ℝ} (hn : ∀ x i, 0 ≤ p x i)
    (A : Ω → ℝ) (a : I → ℝ) : 0 ≤ predictionError μ p A a :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun x => mul_nonneg (hn x i) (sq_nonneg _)

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    [IsProbabilityMeasure μ] {p : Ω → I → ℝ} {A : Ω → ℝ}
    (hp : ∀ i, Continuous (fun x => p x i)) (hn : ∀ x i, 0 ≤ p x i)
    (hs : ∀ x, ∑ i, p x i = 1) (hA : Continuous A)

include hp hs in
theorem sum_record_integral {F : Ω → ℝ} (hF : Continuous F) :
    (∑ i, ∫ x, p x i * F x ∂μ) = ∫ x, F x ∂μ := by
  rw [← integral_finsetSum _ (f := fun i x => p x i * F x) (fun i _ =>
    ((hp i).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp_rw [← Finset.sum_mul, hs, one_mul]

include hp hn hs hA

theorem predictionError_decomposition (a : I → ℝ) :
    predictionError μ p A a =
      (∫ x, A x ^ 2 ∂μ) - (∑ i, mass μ p i * (estimate μ p A i)^2) +
        ∑ i, mass μ p i * (a i - estimate μ p A i)^2 := by
  rw [predictionError, ← sum_record_integral μ hp hs (F := fun x => A x^2) (hA.pow 2),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : Integrable (fun x => p x i * A x ^ 2) μ :=
    ((hp i).mul (hA.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x => 2 * a i * (A x * p x i)) μ :=
    ((hA.mul (hp i)).integrable_of_hasCompactSupport
      (μ := μ) (.of_compactSpace _)).const_mul (2 * a i)
  have h₃ : Integrable (fun x => a i ^ 2 * p x i) μ :=
    ((hp i).integrable_of_hasCompactSupport
      (μ := μ) (.of_compactSpace _)).const_mul (a i ^ 2)
  have he (x) : p x i * (A x - a i)^2 =
      p x i * A x ^ 2 - 2 * a i * (A x * p x i) + a i ^ 2 * p x i := by ring
  simp_rw [he]
  have h₄ : Integrable (fun x => p x i * A x ^ 2 - 2 * a i * (A x * p x i)) μ := h₁.sub h₂
  rw [integral_add h₄ h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
  change (∫ x, p x i * A x ^ 2 ∂μ) - 2 * a i * score μ p A i + a i ^ 2 * mass μ p i = _
  rw [← mass_mul_estimate μ (fun j => (hp j).measurable) hn hs A i]
  ring

theorem predictionError_estimate :
    predictionError μ p A (estimate μ p A) =
      (∫ x, A x ^ 2 ∂μ) - ∑ i, mass μ p i * (estimate μ p A i)^2 := by
  rw [predictionError_decomposition μ hp hn hs hA]
  simp

theorem predictionError_min (a : I → ℝ) :
    predictionError μ p A (estimate μ p A) ≤ predictionError μ p A a := by
  rw [predictionError_estimate μ hp hn hs hA, predictionError_decomposition μ hp hn hs hA]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (integral_nonneg fun x => hn x i) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
end
