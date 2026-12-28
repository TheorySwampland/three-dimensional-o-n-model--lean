module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A deterministic reference drift bounds the information paid for two reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω I J : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ} {h k : ℝ}

variable {K : Type} [Fintype K] {S : K → Ω → ℝ} {X : Ω → ℝ}

private theorem square_shift {E : Type} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {F : E → ℝ} (hf : Integrable F P) (hf' : Integrable (fun x => F x ^ 2) P) (a : ℝ) :
    (∫ x, (F x - a) ^ 2 ∂P) =
      (∫ x, F x ^ 2 ∂P) - 2 * a * (∫ x, F x ∂P) + a ^ 2 := by
  have he (x) : (F x - a) ^ 2 = F x ^ 2 - 2 * a * F x + a ^ 2 := by ring
  have hu : Integrable (fun x => F x ^ 2 - 2 * a * F x) P := hf'.sub (hf.const_mul _)
  simp_rw [he]
  rw [integral_add hu (integrable_const _), integral_sub hf' (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

theorem risk_reference (μ : ProbabilityMeasure Ω)
    (hs : ∀ u, Continuous (S u)) (hx : Continuous X) (a : ℝ) :
    risk μ S X + (∫ p, (mean μ S X p - a) ^ 2 ∂μ.toMeasure.prod (Heat.noise K)) =
      ∫ x, (X x - a) ^ 2 ∂μ.toMeasure := by
  have h₀ : Integrable X μ.toMeasure := hx.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun x => X x ^ 2) μ.toMeasure :=
    (hx.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu := integrable_mean μ hs hx
  have hm : Integrable (fun p => mean μ S X p ^ 2) (μ.toMeasure.prod (Heat.noise K)) := by
    obtain ⟨D, hd⟩ := compact_bound hx
    have ht := fun i => (hs i).measurable
    simp only [sq]
    refine hu.mul_bdd (measurable_mean μ ht hx.measurable).aestronglyMeasurable
      (c := D) (.of_forall fun p => ?_)
    have hp := post_probability μ ht (report S p)
    exact (Real.norm_eq_abs _).trans_le (abs_mean (post μ S (report S p)) hd)
  rw [risk_eq μ hs hx, value_eq_sq μ hs hx, square_shift hu hm, square_shift h₀ h₁,
    integral_mean μ hs hx]
  ring

theorem risk_left_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (hX : Continuous X)
    (k t : ℝ) :
    HasDerivAt (fun r => risk μ (left A B k r) X)
      (-(2 * (t * ∑ i, cross μ (left A B k t) X (A i)))) t := by
  have hd := (line_left hA hB k).risk_derivative μ hX t
  have he (i : I) : left A B k t (.inl i) = fun x => t * A i x := rfl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cov_zero, mul_zero,
    integral_zero, Finset.sum_const_zero, add_zero, he, cov_const_mul_right,
    mul_assoc t, ← sq, integral_const_mul, ← Finset.mul_sum] at hd
  exact hd

theorem risk_left_antitone (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (hX : Continuous X) (k : ℝ) :
    Antitone fun h => risk μ (two A B h k) X := by
  have hd := risk_left_derivative μ hA hB hX k
  have hc : Continuous fun t => risk μ (left A B k t) X :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : AntitoneOn (fun t => risk μ (left A B k t) X) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_)
    have ht' : 0 ≤ t := interior_subset ht
    exact neg_nonpos.mpr (mul_nonneg zero_le_two (mul_nonneg ht'
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)))
  exact fun r s hrs => hm (Real.sqrt_nonneg r) (Real.sqrt_nonneg s) (Real.sqrt_le_sqrt hrs)

theorem improvement_le_reference (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (c : I → ℝ) (hh : h ≤ 1) :
    improvement μ A B h 1 ≤ ∑ i, ∫ p, (mean μ (two A B 1 1) (A i) p - c i) ^ 2
      ∂μ.toMeasure.prod (Heat.noise (I ⊕ J)) := by
  rw [improvement, uncertainty, uncertainty, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := risk_reference μ (continuous_two hA hB h 0) (hA i) (c i)
  have h₂ := risk_reference μ (continuous_two hA hB 1 1) (hA i) (c i)
  have hm := risk_left_antitone μ hA hB (hA i) 1 hh
  have hp : 0 ≤ ∫ p, (mean μ (two A B h 0) (A i) p - c i) ^ 2
      ∂μ.toMeasure.prod (Heat.noise (I ⊕ J)) :=
    integral_nonneg fun _ => sq_nonneg _
  linarith only [h₁, h₂, hm, hp]

/-- The reference can be chosen afresh for each fixed prior. Only the
prediction error on one of the two complementary blocks is needed. -/
theorem information_le_reference (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (c : I → ℝ) :
    2 * information μ A B 1 1 ≤ ∑ i, ∫ p, (mean μ (two A B 1 1) (A i) p - c i) ^ 2
      ∂μ.toMeasure.prod (Heat.noise (I ⊕ J)) := by
  have hc : Continuous fun h => improvement μ A B h 1 :=
    continuous_improvement μ hA hB continuous_id continuous_const
  rw [integral_first μ hA hB]
  refine (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
    intervalIntegrable_const (fun h hh => improvement_le_reference μ hA hB c hh.2)).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
