module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Expectation

/-! Identify the mutual information as a rectangular increment of expected log density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem noise_gain_left (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) (p : Sample Ω (I ⊕ J)) (x : Ω) :
    Heat.pdf 1 (signal (two A B h 0) x) (report (two A B h 0) p) =
      Heat.pdf 1 (signal (scale A h) x) (report (two A B h k) p ∘ Sum.inl) *
        Heat.pdf 1 0 (p.2 ∘ Sum.inr) := by
  simp only [Heat.pdf, Fintype.prod_sum_type, signal, report_apply, Function.comp_apply,
    two, Sum.elim_inl, Sum.elim_inr, scale, Real.sqrt_zero, zero_mul, zero_add, Pi.zero_apply]

omit [MeasurableSpace Ω] in
private theorem noise_gain_right (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) (p : Sample Ω (I ⊕ J)) (x : Ω) :
    Heat.pdf 1 (signal (two A B 0 k) x) (report (two A B 0 k) p) =
      Heat.pdf 1 0 (p.2 ∘ Sum.inl) *
        Heat.pdf 1 (signal (scale B k) x) (report (two A B h k) p ∘ Sum.inr) := by
  simp only [Heat.pdf, Fintype.prod_sum_type, signal, report_apply, Function.comp_apply,
    two, Sum.elim_inl, Sum.elim_inr, scale, Real.sqrt_zero, zero_mul, zero_add, Pi.zero_apply]

omit [MeasurableSpace Ω] in
private theorem noise_base (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (p : Sample Ω (I ⊕ J)) (x : Ω) :
    Heat.pdf 1 (signal (two A B 0 0) x) (report (two A B 0 0) p) =
      Heat.pdf 1 0 (p.2 ∘ Sum.inl) * Heat.pdf 1 0 (p.2 ∘ Sum.inr) := by
  simp only [Heat.pdf, Fintype.prod_sum_type, signal, report_apply, Function.comp_apply,
    two, Sum.elim_inl, Sum.elim_inr, scale, Real.sqrt_zero, zero_mul, zero_add, Pi.zero_apply]

variable [TopologicalSpace Ω]

omit [MeasurableSpace Ω] [Fintype I] in
theorem continuous_scale (hA : ∀ i, Continuous (A i)) (h : ℝ) (i : I) :
    Continuous (scale A h i) := continuous_const.mul (hA i)

omit [MeasurableSpace Ω] [Fintype I] [Fintype J] in
theorem continuous_two (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (h k : ℝ) (i : I ⊕ J) : Continuous (two A B h k i) := by
  cases i with
  | inl i => exact continuous_scale hA h i
  | inr j => exact continuous_scale hB k j

variable [OpensMeasurableSpace Ω]

theorem infoDensity_eq (μ : ProbabilityMeasure Ω) (hA : ∀ i, Continuous (A i))
    (hB : ∀ j, Continuous (B j)) (h k : ℝ) (p : Sample Ω (I ⊕ J)) :
    infoDensity μ A B h k (report (two A B h k) p) =
      logOutput μ (two A B h k) p - logOutput μ (two A B h 0) p -
      logOutput μ (two A B 0 k) p + logOutput μ (two A B 0 0) p := by
  let y := report (two A B h k) p
  let L := Heat.density μ.toMeasure (signal (scale A h)) 1 (y ∘ Sum.inl)
  let R := Heat.density μ.toMeasure (signal (scale B k)) 1 (y ∘ Sum.inr)
  let N := Heat.pdf 1 (0 : I → ℝ) (p.2 ∘ Sum.inl)
  let M := Heat.pdf 1 (0 : J → ℝ) (p.2 ∘ Sum.inr)
  have hl : L ≠ 0 := (Heat.density_pos μ.toMeasure
    (measurable_signal fun i => (continuous_scale hA h i).measurable) one_pos _).ne'
  have hr : R ≠ 0 := (Heat.density_pos μ.toMeasure
    (measurable_signal fun j => (continuous_scale hB k j).measurable) one_pos _).ne'
  have hm : M ≠ 0 := (Heat.pdf_pos one_pos _ _).ne'
  have hn : N ≠ 0 := (Heat.pdf_pos one_pos _ _).ne'
  have hu := (Heat.density_pos μ.toMeasure (measurable_signal fun i =>
    (continuous_two hA hB h k i).measurable) one_pos y).ne'
  have h₁ : logOutput μ (two A B h 0) p = Real.log (L * M) := by
    simp only [logOutput, Heat.density, noise_gain_left A B h k p, integral_mul_const]
    rfl
  have h₂ : logOutput μ (two A B 0 k) p = Real.log (N * R) := by
    simp only [logOutput, Heat.density, noise_gain_right A B h k p, integral_const_mul]
    rfl
  have h₀ : logOutput μ (two A B 0 0) p = Real.log (N * M) := by
    simp only [logOutput, Heat.density, noise_base, integral_const, probReal_univ, one_smul]
    rfl
  rw [h₁, h₂, h₀, infoDensity, Real.log_div hu (mul_ne_zero hl hr),
    Real.log_mul hl hr, Real.log_mul hl hm, Real.log_mul hn hr, Real.log_mul hn hm]
  change logOutput μ (two A B h k) p - (Real.log L + Real.log R) = _
  ring

variable [CompactSpace Ω]

theorem integrable_infoDensity (μ : ProbabilityMeasure Ω) (hA : ∀ i, Continuous (A i))
    (hB : ∀ j, Continuous (B j)) (h k : ℝ) :
    Integrable (fun p => infoDensity μ A B h k (report (two A B h k) p))
      (μ.toMeasure.prod (Heat.noise (I ⊕ J))) := by
  have hi (a b : ℝ) := integrable_logOutput μ (continuous_two hA hB a b)
  simp_rw [infoDensity_eq μ hA hB h k]
  exact (((hi h k).sub (hi h 0)).sub (hi 0 k)).add (hi 0 0)

theorem information_eq (μ : ProbabilityMeasure Ω) (hA : ∀ i, Continuous (A i))
    (hB : ∀ j, Continuous (B j)) (h k : ℝ) :
    information μ A B h k =
      energy μ (two A B h k) - energy μ (two A B h 0) -
      energy μ (two A B 0 k) + energy μ (two A B 0 0) := by
  have hi (a b : ℝ) := integrable_logOutput μ (continuous_two hA hB a b)
  unfold information energy
  simp_rw [infoDensity_eq μ hA hB h k]
  rw [integral_add (show Integrable (fun p => logOutput μ (two A B h k) p -
    logOutput μ (two A B h 0) p - logOutput μ (two A B 0 k) p) _
    from ((hi h k).sub (hi h 0)).sub (hi 0 k)) (hi 0 0),
    integral_sub (show Integrable (fun p => logOutput μ (two A B h k) p -
      logOutput μ (two A B h 0) p) _ from (hi h k).sub (hi h 0)) (hi 0 k),
    integral_sub (hi h k) (hi h 0)]

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
