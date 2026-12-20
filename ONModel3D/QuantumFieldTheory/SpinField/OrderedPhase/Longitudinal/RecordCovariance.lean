module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PredictionError
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Orthogonal splitting in longitudinal-zero/proof.md, lines 99–112.
The projected term uses Cauchy–Schwarz on the record masses. The residual
term uses it for each weighted integral and then for the sum of records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {Ω I : Type*} [Fintype I]

private theorem abs_sum_le_of_pair_bound {a b c : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, |c i| ≤ √(a i) * √(b i)) :
    |∑ i, c i| ≤ √(∑ i, a i) * √(∑ i, b i) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hc i).trans
    (Real.sum_sqrt_mul_sqrt_le _ ha hb))

variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → I → ℝ} {A Q : Ω → ℝ}
    (hp : ∀ i, Continuous (fun x => p x i)) (hn : ∀ x i, 0 ≤ p x i)
    (hs : ∀ x, ∑ i, p x i = 1) (hA : Continuous A) (hQ : Continuous Q)

private theorem abs_weighted_integral_mul_le {w : Ω → ℝ} (hw : Continuous w)
    (hw₀ : ∀ x, 0 ≤ w x) (hF : Continuous A) (hG : Continuous Q) :
    |∫ x, w x * (A x * Q x) ∂μ| ≤
      √(∫ x, w x * A x^2 ∂μ) * √(∫ x, w x * Q x^2 ∂μ) := by
  have hi {F : Ω → ℝ} (hF : Continuous F) :
      Integrable (fun x => (√(w x) * F x)^2) μ :=
    ((hw.sqrt.mul hF).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x) : √(w x) * A x * (√(w x) * Q x) = w x * (A x * Q x) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw₀ x)]
  simpa only [he, mul_pow, Real.sq_sqrt (hw₀ _)] using
    Wick.abs_integral_mul_le_sqrt (hi hF) (hi hG)

include hp hn hs hA hQ

theorem integral_mul_split_prediction (a : I → ℝ) :
    (∫ x, A x * Q x ∂μ) = (∑ i, mass μ p i * a i * estimate μ p Q i) +
      ∑ i, ∫ x, p x i * ((A x - a i) * Q x) ∂μ := by
  rw [← sum_record_integral μ hp hs (F := fun x => A x * Q x) (hA.mul hQ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : Integrable (fun x => a i * (Q x * p x i)) μ :=
    (continuous_const.mul (hQ.mul (hp i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x => p x i * ((A x - a i) * Q x)) μ :=
    ((hp i).mul ((hA.sub continuous_const).mul hQ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (x) : p x i * (A x * Q x) =
      a i * (Q x * p x i) + p x i * ((A x - a i) * Q x) := by ring
  simp_rw [he]
  rw [integral_add h₁ h₂, integral_const_mul, add_left_inj]
  change a i * score μ p Q i = _
  rw [← mass_mul_estimate μ (fun j => (hp j).measurable) hn hs Q i]
  ring

omit hQ in
private theorem projected_mul_le (Q : Ω → ℝ) :
    |∑ i, mass μ p i * estimate μ p A i * estimate μ p Q i| ≤
      √(∫ x, A x^2 ∂μ) * √(∑ i, mass μ p i * (estimate μ p Q i)^2) := by
  have hm (i) : 0 ≤ mass μ p i := integral_nonneg fun x => hn x i
  have hi : Integrable (fun x => A x^2) μ :=
    (hA.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := sum_mass_mul_estimate_sq_le μ (fun i => (hp i).measurable) hn hs hA.measurable hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))
  refine abs_sum_le_of_pair_bound (fun i => mul_nonneg (hm i) (sq_nonneg _))
    (fun i => mul_nonneg (hm i) (sq_nonneg _)) fun i => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hm i), Real.sqrt_mul (hm i),
    Real.sqrt_mul (hm i), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, mul_mul_mul_comm,
    Real.mul_self_sqrt (hm i), mul_assoc]

theorem abs_integral_mul_le_prediction :
    |∫ x, A x * Q x ∂μ| ≤
      √(∫ x, A x^2 ∂μ) * √(∑ i, mass μ p i * (estimate μ p Q i)^2) +
      √(predictionError μ p A (estimate μ p A)) * √(∫ x, Q x^2 ∂μ) := by
  rw [integral_mul_split_prediction μ hp hn hs hA hQ (estimate μ p A)]
  refine (abs_add_le _ _).trans (add_le_add (projected_mul_le μ hp hn hs hA Q) ?_)
  rw [predictionError, ← sum_record_integral μ hp hs (F := fun x => Q x^2) (hQ.pow 2)]
  refine abs_sum_le_of_pair_bound
    (fun i => integral_nonneg fun x => mul_nonneg (hn x i) (sq_nonneg _))
    (fun i => integral_nonneg fun x => mul_nonneg (hn x i) (sq_nonneg _)) fun i => ?_
  exact abs_weighted_integral_mul_le μ (hp i) (fun x => hn x i) (hA.sub continuous_const) hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
