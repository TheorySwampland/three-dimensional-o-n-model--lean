module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Bayes

/-! # Expected change in a local posterior marginal

The maximizing test can see the full observation. Its dependence on
the latent configuration is limited to the recorded local variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Root
open Gap.Report (Test)

variable {I J E : Type} [Fintype I] [Fintype J] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E]
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {F : SpinConfiguration 2 → E}

theorem witness (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u))
    (hF : Measurable F) {A : Finset Site} (ha : DependsOn F (A : Set Site)) :
    ∃ g : Noise I → SpinConfiguration 2 → ℝ, Test (Function.uncurry g) 1 ∧
      (∀ y, DependsOn (g y) (A : Set Site)) ∧
      ∀ y, tvDist (image ν S y F) (image ν T (Trim.noise e y) F) =
        (∫ σ, g y σ ∂post ν S y) - ∫ σ, g y σ ∂post ν T (Trim.noise e y) := by
  have he := (Trim.preserving_noise e).measurable
  let κ := (lawAt ν hS).map F
  let η := ((lawAt ν hT).map F).comap (Trim.noise e) he
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hF
  have : IsMarkovKernel ((lawAt ν hT).map F) := Kernel.IsMarkovKernel.map _ hF
  have : IsMarkovKernel η := by unfold η; infer_instance
  let f := sign κ η
  have hf : Test (Function.uncurry f) 1 := sign_test κ η
  refine ⟨fun y σ => f y (F σ),hf.comp (measurable_id.prodMap hF),?_,?_⟩
  · exact fun y _ _ h => congrArg (f y) (ha h)
  intro y
  have hm := (by_section hf y).1.stronglyMeasurable
  have hκ : κ y = image ν S y F := lawAt_map ν hS hF y
  have hη : η y = image ν T (Trim.noise e y) F := lawAt_map ν hT hF _
  have hh : tvDist (κ y) (η y) = (∫ x, f y x ∂κ y) - ∫ x, f y x ∂η y :=
    sign_eq κ η y
  rw [hκ,hη,image,image,integral_map_of_stronglyMeasurable hF hm,
    integral_map_of_stronglyMeasurable hF hm] at hh
  exact hh

theorem mean_of_test (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u))
    {g : Noise I → SpinConfiguration 2 → ℝ} (hg : Test (Function.uncurry g) 1) :
    (∫ p, ((∫ σ, g (output S p) σ ∂post ν S (output S p)) -
      ∫ σ, g (output S p) σ ∂post ν T (Trim.noise e (output S p)))
      ∂ν.toMeasure.prod (Grid.noise I)) =
    (∫ p, g (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) -
      ∫ p, ∫ σ, g (output S p) σ ∂post ν T (Trim.noise e (output S p))
        ∂ν.toMeasure.prod (Grid.noise I) := by
  have hm := measurable_output hS
  have hh : Test (Function.uncurry (fun p => g (output S p))) 1 :=
    hg.comp (hm.prodMap measurable_id)
  have hf := integrate_post ν hS hm hh
  have hu := integrate_post ν hT (y := fun p => Trim.noise e (output S p))
    ((Trim.preserving_noise e).measurable.comp hm) hh
  rw [integral_sub (hf.integrable _) (hu.integrable _),average ν hS hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
