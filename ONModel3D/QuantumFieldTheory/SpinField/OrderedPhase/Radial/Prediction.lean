module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PredictionError
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional association in continuity/small.md, lines 35–38.
The product of the two signed readings is a difference of squares.
A record of zero mass has zero weighted second moment as well. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Longitudinal.Sparse

variable {Ω I : Type*} [Fintype I] [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Ω → I → ℝ} {A B : Ω → ℝ}

theorem predictionError_le_of_association (hp : ∀ i, Continuous (fun x => p x i))
    (hn : ∀ x i, 0 ≤ p x i) (hs : ∀ x, ∑ i, p x i = 1)
    (hA : Continuous A) (hB : Continuous B) (M : ℝ)
    (ha : ∀ i, (∫ x, p x i ∂μ) * (∫ x, p x i * ((M * A x + B x) * (M * A x - B x)) ∂μ) ≥
      (∫ x, p x i * (M * A x + B x) ∂μ) * (∫ x, p x i * (M * A x - B x) ∂μ)) :
    predictionError μ p B (estimate μ p B) ≤ M^2 * predictionError μ p A (estimate μ p A) := by
  rw [predictionError_estimate μ hp hn hs hB, predictionError_estimate μ hp hn hs hA,
    ← sum_record_integral μ hp hs (F := fun x => B x^2) (hB.pow 2),
    ← sum_record_integral μ hp hs (F := fun x => A x^2) (hA.pow 2),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : 0 ≤ mass μ p i := integral_nonneg fun x => hn x i
  rcases hm.eq_or_lt with hz | hpos
  · have hw := (integral_eq_zero_iff_of_nonneg (fun x => hn x i)
      ((hp i).integrable_of_hasCompactSupport (.of_compactSpace _))).mp hz.symm
    have he (F : Ω → ℝ) : (∫ x, p x i * F x^2 ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hw] with x hx
      change p x i = 0 at hx
      simp only [hx, zero_mul, Pi.zero_apply]
    rw [he B, he A, ← hz, zero_mul, zero_mul, sub_zero, mul_zero]
  have hi {F : Ω → ℝ} (hF : Continuous F) : Integrable (fun x => p x i * F x) μ :=
    ((hp i).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun x => M * (p x i * A x)) μ := (hi hA).const_mul M
  have h₂ : Integrable (fun x => M^2 * (p x i * A x^2)) μ :=
    (hi (F := fun x => A x^2) (hA.pow 2)).const_mul _
  have h₃ := hi (F := fun x => B x^2) (hB.pow 2)
  have hprod (x) : p x i * ((M * A x + B x) * (M * A x - B x)) =
      M^2 * (p x i * A x^2) - p x i * B x^2 := by ring
  have he (F : Ω → ℝ) : (∫ x, p x i * F x ∂μ) = mass μ p i * estimate μ p F i := by
    rw [mass_mul_estimate μ (fun k => (hp k).measurable) hn hs F i, score]
    simp_rw [mul_comm (F _)]
  have hh := ha i
  simp_rw [hprod, mul_add (p _ i), mul_sub (p _ i), mul_left_comm (p _ i) M] at hh
  rw [integral_sub h₂ h₃, integral_add h₁ (hi hB), integral_sub h₁ (hi hB),
    integral_const_mul, integral_const_mul, he A, he B] at hh
  apply (mul_le_mul_iff_right₀ hpos).mp
  unfold mass at *
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
