module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Continuity

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Conditional Gaussian information from the full matrix of posterior cross-covariances. -/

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

theorem integral_improvement (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (h : ℝ) :
    (∫ k in (0 : ℝ)..1, total μ A B h k) = improvement μ A B h 1 := by
  have hc : Continuous (improvement μ A B h) :=
    continuous_improvement μ hA hB continuous_const continuous_id
  have ht : Continuous (total μ A B h) := continuous_total μ hA hB continuous_const continuous_id
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun k hk => improvement_derivative μ hA hB h hk.1) (ht.intervalIntegrable 0 1)
  rwa [show improvement μ A B h 0 = 0 by exact sub_self _, sub_zero] at he

theorem integral_first (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    2 * information μ A B 1 1 = ∫ h in (0 : ℝ)..1, improvement μ A B h 1 := by
  have hc := continuous_information_left μ hA hB 1
  have hi : Continuous fun h => improvement μ A B h 1 :=
    continuous_improvement μ hA hB continuous_id continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun h hh => information_derivative μ hA hB hh.1 1) ((hi.div_const 2).intervalIntegrable 0 1)
  have hz : information μ A B 0 1 = 0 := by
    rw [information_eq μ hA hB]
    ring
  rw [intervalIntegral.integral_div, hz, sub_zero] at he
  linarith only [he]

/-- The hidden law may already condition on any previously released data.
The expectation on the right always uses the two actual reports. -/
theorem integral_total (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    2 * information μ A B 1 1 = ∫ h in (0 : ℝ)..1, ∫ k in (0 : ℝ)..1, total μ A B h k := by
  simp_rw [integral_improvement μ hA hB]
  exact integral_first μ hA hB

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem total_nonneg (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) : 0 ≤ total μ A B h k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

theorem information_nonneg (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    0 ≤ information μ A B 1 1 := by
  have hu : 0 ≤ 2 * information μ A B 1 1 := by
    rw [integral_total μ hA hB]
    exact intervalIntegral.integral_nonneg zero_le_one fun h _ =>
      intervalIntegral.integral_nonneg zero_le_one fun k _ => total_nonneg μ A B h k
  linarith only [hu]

theorem information_le (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    {C : ℝ} (hC : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      total μ A B h k ≤ C) : information μ A B 1 1 ≤ C / 2 := by
  have ht (h : ℝ) : Continuous (total μ A B h) :=
    continuous_total μ hA hB continuous_const continuous_id
  have hi : Continuous fun h => improvement μ A B h 1 :=
    continuous_improvement μ hA hB continuous_id continuous_const
  have hc : IntervalIntegrable (fun _ => C) volume (0 : ℝ) 1 := intervalIntegrable_const
  have he : (∫ _ in (0 : ℝ)..1, C) = C := by simp
  rw [le_div_iff₀ zero_lt_two, mul_comm, integral_first μ hA hB]
  refine (intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable 0 1) hc
    (fun h hh => ?_)).trans_eq he
  rw [← integral_improvement μ hA hB]
  exact (intervalIntegral.integral_mono_on zero_le_one ((ht h).intervalIntegrable 0 1) hc
    (hC h hh)).trans_eq he

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
