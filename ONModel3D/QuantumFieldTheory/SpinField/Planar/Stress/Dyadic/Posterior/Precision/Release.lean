module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Conditional

/-! Bounds for conditional relative entropy after a random prior or a Gaussian observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

open InformationTheory
open scoped ENNReal

variable {E Ω I J K : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [Fintype K]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ} {T : K → Ω → ℝ}

def pairKL (ν : Measure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ) : ℝ≥0∞ :=
  klDiv ((Heat.observed ν (signal (two A B 1 1)) 1).map (blocks I J))
    ((Heat.observed ν (signal (scale A 1)) 1).prod (Heat.observed ν (signal (scale B 1)) 1))

def penalty (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (c : I → ℝ) : ℝ :=
  ∑ i, ∫ p, (mean μ (two A B 1 1) (A i) p - c i) ^ 2
    ∂μ.toMeasure.prod (Heat.noise (I ⊕ J))

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]

theorem pairKL_eq (μ : ProbabilityMeasure Ω) (hA : ∀ i, Continuous (A i))
    (hB : ∀ j, Continuous (B j)) :
    pairKL μ.toMeasure A B = ENNReal.ofReal (information μ A B 1 1) :=
  klDiv_eq μ hA hB 1 1

theorem integral_pairKL (ρ : Measure E) [IsFiniteMeasure ρ]
    (μ : E → ProbabilityMeasure Ω) (hμ : Measurable fun e => (μ e).toMeasure)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    (∫⁻ e, pairKL (μ e).toMeasure A B ∂ρ) =
      ENNReal.ofReal (∫ e, information (μ e) A B 1 1 ∂ρ) := by
  simp_rw [fun e => pairKL_eq (μ e) hA hB]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_prior_information ρ μ hμ hA hB)
    (.of_forall fun e => information_nonneg (μ e) hA hB)).symm

theorem integrable_penalty (ρ : Measure E) [IsFiniteMeasure ρ]
    (μ : E → ProbabilityMeasure Ω) (hμ : Measurable fun e => (μ e).toMeasure)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (c : I → ℝ) :
    Integrable (fun e => penalty (μ e) A B c) ρ := by
  let κ : Kernel E Ω := ⟨fun e => (μ e).toMeasure, hμ⟩
  have hk : IsMarkovKernel κ := ⟨fun e => (μ e).property⟩
  let S := two A B 1 1
  have hs (u) : Measurable (S u) := (continuous_two hA hB 1 1 u).measurable
  unfold penalty
  refine integrable_finsetSum _ fun i _ => ?_
  have hm := measurable_mean_family μ hμ (S := fun _ => S) (X := fun _ => A i)
    (fun u => (hs u).comp measurable_snd) ((hA i).measurable.comp measurable_snd)
  have hu := ((hm.sub (measurable_const (a := c i))).pow_const 2).stronglyMeasurable
  have hm' := (hu.integral_kernel_prod_right' (κ := κ.prod (Kernel.const E (Heat.noise (I ⊕ J))))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hm'
  obtain ⟨D, hd⟩ := compact_bound (hA i)
  refine Integrable.of_bound hm'.aestronglyMeasurable ((D + |c i|) ^ 2)
    (.of_forall fun e => ?_)
  rw [Real.norm_eq_abs]
  refine abs_mean ((μ e).toMeasure.prod (Heat.noise (I ⊕ J))) fun p => ?_
  have hp := post_probability (μ e) hs (report S p)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (abs_mean (post (μ e) S (report S p)) hd) le_rfl)) 2

def prior (κ : Kernel E Ω) [IsMarkovKernel κ] (e : E) : ProbabilityMeasure Ω :=
  ⟨κ e, inferInstance⟩

theorem kernel_le (ρ : Measure E) [IsFiniteMeasure ρ]
    (κ : Kernel E Ω) [IsMarkovKernel κ]
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (c : I → ℝ) :
    (∫⁻ e, pairKL (κ e) A B ∂ρ) ≤
      ENNReal.ofReal ((∫ e, penalty (prior κ e) A B c ∂ρ) / 2) := by
  have hμ : Measurable fun e => (prior κ e).toMeasure := κ.measurable
  refine (integral_pairKL ρ (prior κ) hμ hA hB).trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [le_div_iff₀ zero_lt_two, mul_comm, ← integral_const_mul]
  exact integral_mono_of_nonneg
    (.of_forall fun e => mul_nonneg zero_le_two (information_nonneg _ hA hB))
    (integrable_penalty ρ (prior κ) hμ hA hB c)
    (.of_forall fun e => information_le_reference _ hA hB c)

theorem conditioned_klDiv_le (μ : ProbabilityMeasure Ω) (hT : ∀ u, Continuous (T u))
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (c : I → ℝ) :
    (∫⁻ z, pairKL (post μ T z) A B ∂Heat.observed μ.toMeasure (signal T) 1) ≤
      ENNReal.ofReal ((∑ i, ∫ p, (mean μ (Sum.elim T (two A B 1 1)) (A i) p - c i) ^ 2
        ∂μ.toMeasure.prod (Heat.noise (K ⊕ (I ⊕ J)))) / 2) := by
  have hp := Heat.probability_observed μ.toMeasure
    (measurable_signal (fun k => (hT k).measurable)) 1
  refine (integral_pairKL (Heat.observed μ.toMeasure (signal T) 1)
    (posteriorLaw μ hT) (measurable_posteriorLaw μ hT) hA hB).trans_le
    (ENNReal.ofReal_le_ofReal ?_)
  rw [le_div_iff₀ zero_lt_two, mul_comm, ← integral_const_mul]
  exact information_conditioned μ hT hA hB c

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
