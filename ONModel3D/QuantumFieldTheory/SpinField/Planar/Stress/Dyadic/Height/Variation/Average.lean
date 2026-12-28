module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Plan

/-! # Returning a posterior error estimate to the real observations

The test may read the spin configuration, the whole public plan and
the realized table. The average posterior error is exactly the same
as the average of that test on the original experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)
open StatisticalMechanics.FixedCenter.Five

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {S : Ω → I × Fin 2 → Observable}
    {W : SpinConfiguration 2 × Ω × Noise I → ℝ} {D a b : ℝ}
    {A B : Finset Site}

theorem tv_fiber (ν : Grid.Law) (η : Ω)
    (hS : ∀ i, Measurable (S η i)) (hW : Test W D)
    (h : ∀ y,
      let P := Heat.post ν.toMeasure (table (S η)) 1 y
      Endpoint.gap P A B ≤ a * (b + 2 * ∫ σ, W (σ,η,y) ∂P)) :
    Endpoint.tv ν (S η) A B ≤
      a * (b + 2 * ∫ p, W (p.1,η,output (S η) p) ∂ν.toMeasure.prod (Grid.noise I)) := by
  let μ := ν.toMeasure.prod (Grid.noise I)
  let F (p : Source I) := W (p.1,η,p.2)
  have hf : Test F D := hW.comp (measurable_fst.prodMk
    (measurable_const.prodMk measurable_snd))
  have hi : Integrable (fun p => F (p.1, output (S η) p)) μ :=
    (hf.comp (measurable_fst.prodMk (measurable_output hS))).integrable _
  obtain ⟨hu,hv⟩ := integral_sample (ν := ν) hS hf.1 hi
  let g (p : Source I) := a * (b + 2 * Posterior.sample ν (S η) F p)
  have hg : Integrable g μ := ((integrable_const b).add (hu.const_mul 2)).const_mul a
  refine (integral_mono ((Endpoint.gap_kernel (Endpoint.base ν hS) A B).integrable μ)
    hg ?_).trans_eq ?_
  · intro p
    unfold g Posterior.sample
    rw [posterior_eq_integral ν hS]
    exact h (output (S η) p)
  unfold g
  rw [integral_const_mul,integral_add (integrable_const _) (hu.const_mul _),
    integral_const_mul,hv,integral_const,probReal_univ,one_smul]

private theorem reindex (ν : Grid.Law) (π : Measure Ω) [IsProbabilityMeasure π] :
    MeasurePreserving
      (fun p : SpinConfiguration 2 × Ω × Noise I => (p.2.1,p.1,p.2.2))
      (ν.toMeasure.prod (π.prod (Grid.noise I))) (π.prod (ν.toMeasure.prod (Grid.noise I))) := by
  have hp : MeasurePreserving Prod.swap (ν.toMeasure.prod π) (π.prod ν.toMeasure) :=
    Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc π ν.toMeasure (Grid.noise I)).comp
    ((hp.prod (MeasurePreserving.id (Grid.noise I))).comp
      ((measurePreserving_prodAssoc ν.toMeasure π (Grid.noise I)).symm _))

theorem tv_average (ν : Grid.Law) (π : Measure Ω) [IsProbabilityMeasure π]
    (hS : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 i p.2)
    (hW : Test W D)
    (h : ∀ η y,
      let P := Heat.post ν.toMeasure (table (S η)) 1 y
      Endpoint.gap P A B ≤ a * (b + 2 * ∫ σ, W (σ,η,y) ∂P)) :
    (∫ η, Endpoint.tv ν (S η) A B ∂π) ≤ a * (b + 2 * ∫ p,
      W (p.1,p.2.1,output (S p.2.1) (p.1,p.2.2)) ∂ν.toMeasure.prod (π.prod (Grid.noise I))) := by
  let μ := ν.toMeasure.prod (Grid.noise I)
  let f (p : Ω × Source I) := W (p.2.1,p.1,output (S p.1) p.2)
  have hy : Measurable fun p : Ω × Source I => output (S p.1) p.2 :=
    Measurable.of_eval fun c => ((hS c).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply c).comp measurable_snd.snd)
  have hf : Test f D := hW.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk hy))
  have hi : Integrable f (π.prod μ) := hf.integrable _
  have hp := reindex (I := I) ν π
  have he := integral_map_of_stronglyMeasurable (μ := ν.toMeasure.prod (π.prod (Grid.noise I)))
    hp.measurable hf.1.stronglyMeasurable
  rw [hp.map_eq] at he
  let g (η : Ω) := a * (b + 2 * ∫ p, f (η,p) ∂μ)
  have hg : Integrable g π :=
    ((integrable_const b).add (hi.integral_prod_left.const_mul 2)).const_mul a
  refine (integral_mono ((tv_test ν hS A B).integrable π) hg ?_).trans_eq ?_
  · exact fun η => tv_fiber (S := S) ν η (fun i => (hS i).comp measurable_prodMk_left) hW (h η)
  unfold g
  rw [integral_const_mul,integral_add (integrable_const _) (hi.integral_prod_left.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  exact congrArg (fun t : ℝ => a * (b + 2 * t)) ((integral_prod _ hi).symm.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
