module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Gap

/-! # Information from a finite true wall in total variation

The first term is the posterior with the actual Gibbs prior. The
second term is computed using the unchanged noisy observations.
Their difference is controlled by the two observed spin patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I E : Type} [Fintype I] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {ν : Grid.Law} {r : ℕ}
    {S : I × Fin 2 → Observable} {F : SpinConfiguration 2 → E}
    {f : State I r → SpinConfiguration 2 → ℝ}

theorem wall_gap (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1)
    {A : Finset Site} (ha : ∀ p, DependsOn (f p) (A : Set Site)) (y : Noise I) :
    (∫ σ, pairTest f y σ σ ∂post ν S y) - (∫ τ, expect ν S f y τ ∂post ν S y) ≤
      Endpoint.gap (post ν S y) A (cubeWall r) := by
  have := post_probability ν hS y
  refine gap_bound _ (pair_test hf y) ?_ ?_
  · exact fun τ => ha (y,read (cubeWall r) τ)
  intro σ τ τ' he
  have hh : read (cubeWall r) τ = read (cubeWall r) τ' := funext fun i => he i.val i.property
  exact congrArg (fun z => f (y,z) σ) hh

theorem integrated_post (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    {g : Noise I → SpinConfiguration 2 → ℝ} (hg : Test (Function.uncurry g) 1) :
    Integrable (fun p => ∫ σ, g (output S p) σ ∂post ν S (output S p))
      (ν.toMeasure.prod (Grid.noise I)) :=
  ((integrate_post ν hS measurable_id hg).comp (measurable_output hS)).integrable _

theorem wall_compare (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1)
    {A : Finset Site} (ha : ∀ p, DependsOn (f p) (A : Set Site)) :
    (∫ p, conditional r S f p - unconditional r ν S f p
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ Endpoint.tv ν S A (cubeWall r) := by
  let g (y : Noise I) (σ : SpinConfiguration 2) := pairTest f y σ σ
  have hg : Test (Function.uncurry g) 1 :=
    hf.comp ((measurable_fst.prodMk
      ((continuous_read _).measurable.comp measurable_snd)).prodMk measurable_snd)
  have hh := expect_test ν hS hf
  have he : (∫ p, conditional r S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ σ, g (output S p) σ ∂post ν S (output S p) ∂ν.toMeasure.prod (Grid.noise I) :=
    (conditional_identity hν hS hf).trans (average ν hS hg)
  have hu : (∫ p, unconditional r ν S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ τ, expect ν S f (output S p) τ ∂post ν S (output S p)
        ∂ν.toMeasure.prod (Grid.noise I) := average ν hS hh
  have hi := integrated_post ν hS hg
  have hj := integrated_post ν hS hh
  rw [integral_sub ((conditional_test hS hf).integrable _)
    ((unconditional_test ν hS hf).integrable _),he,hu,← integral_sub hi hj]
  exact integral_mono (hi.sub hj) ((Endpoint.gap_kernel (Endpoint.base ν hS) A
    (cubeWall r)).integrable _) fun p => wall_gap ν hS hf ha (output S p)

theorem boundary_projected (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hS : ∀ u, Measurable (S u)) (hs : ∀ u, DependsOn (S u) (box r : Set Site))
    (hF : Measurable F) (hx : DependsOn F (box r : Set Site))
    {A : Finset Site} (ha : DependsOn F (A : Set Site)) :
    (∫ p, tvDist (image ν S (output S p) F)
      (image (prior r p.1) S (output S p) F) ∂ν.toMeasure.prod (Grid.noise I)) ≤
        Endpoint.tv ν S A (cubeWall r) := by
  obtain ⟨g,hg,hd,he⟩ := wall_witness ν hr hS hs hF hx ha
  refine Eq.trans_le (integral_congr_ae ?_) (wall_compare hν hS hg hd)
  exact Filter.Eventually.of_forall fun p => he (output S p) p.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
