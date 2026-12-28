module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Stage

/-! Measurability of Gaussian posteriors and integrability of information for a varying prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω E K : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] {T : K → Ω → ℝ}

theorem measurable_posteriorLaw (μ : ProbabilityMeasure Ω) (hT : ∀ k, Continuous (T k)) :
    Measurable fun z => (posteriorLaw μ hT z).toMeasure := by
  let f (p : (K → ℝ) × Ω) := ENNReal.ofReal (Heat.pdf 1 (signal T p.2) p.1 /
    Heat.density μ.toMeasure (signal T) 1 p.1)
  have ht := measurable_signal (fun k => (hT k).measurable)
  have hf : Measurable f := by
    have hnum := (Heat.measurable_pdf ht 1).comp
      (measurable_swap (α := K → ℝ) (β := Ω))
    have hden := (Heat.continuous_density μ.toMeasure ht 1).measurable
    exact (hnum.div (hden.comp measurable_fst)).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm := (hf.indicator (measurable_snd hs)).lintegral_prod_right' (ν := μ.toMeasure)
  change Measurable fun z => (Heat.post μ.toMeasure (signal T) 1 z) s
  simp only [Heat.post, withDensity_apply _ hs, ← lintegral_indicator hs]
  convert hm using 1
  funext y
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ s <;> simp [Set.indicator, h, f]

variable {I J : Type} [Fintype I] [Fintype J] [CompactSpace Ω]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ}

theorem measurable_information (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun e => (μ e).toMeasure)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    Measurable fun e => information (μ e) A B 1 1 := by
  let m := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hm : Measurable fun z : (E × ℝ) × ℝ => total (μ z.1.1) A B z.1.2 z.2 :=
    measurable_total_family (E := (E × ℝ) × ℝ) (fun z => μ z.1.1)
      (hμ.comp measurable_fst.fst)
      (A := fun _ => A) (B := fun _ => B)
      (fun i => (hA i).measurable.comp measurable_snd)
      (fun j => (hB j).measurable.comp measurable_snd)
      (h := fun z => z.1.2) (k := Prod.snd) measurable_fst.snd measurable_snd
  have hi : Measurable fun e => 2 * information (μ e) A B 1 1 := by
    simp_rw [fun p => integral_total (μ p) hA hB, intervalIntegral.integral_of_le zero_le_one]
    exact ((hm.stronglyMeasurable.integral_prod_right' (ν := m)).integral_prod_right'
      (ν := m)).measurable
  simpa only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hi.div_const 2

theorem integrable_prior_information (ρ : Measure E) [IsFiniteMeasure ρ]
    (μ : E → ProbabilityMeasure Ω) (hμ : Measurable fun e => (μ e).toMeasure)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    Integrable (fun e => information (μ e) A B 1 1) ρ := by
  obtain ⟨D, hd⟩ := signal_bound hA
  obtain ⟨F, hf⟩ := signal_bound hB
  refine Integrable.of_bound (measurable_information μ hμ hA hB).aestronglyMeasurable
    ((Fintype.card I * (Fintype.card J * (2 * (D * F)) ^ 2)) / 2)
    (.of_forall fun e => ?_)
  rw [Real.norm_of_nonneg (information_nonneg _ hA hB)]
  exact information_le (μ e) hA hB fun h _ k _ => total_bound _ hA hB hd hf h k

theorem integrable_information (μ : ProbabilityMeasure Ω) (hT : ∀ k, Continuous (T k))
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) :
    Integrable (fun z => information (posteriorLaw μ hT z) A B 1 1)
      (Heat.observed μ.toMeasure (signal T) 1) := by
  have hp := Heat.probability_observed μ.toMeasure
    (measurable_signal (fun k => (hT k).measurable)) 1
  exact integrable_prior_information _ _ (measurable_posteriorLaw μ hT) hA hB

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
