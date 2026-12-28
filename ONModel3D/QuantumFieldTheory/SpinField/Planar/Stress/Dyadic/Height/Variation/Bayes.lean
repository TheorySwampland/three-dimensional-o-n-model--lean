module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-! # Conditional expectations for a fixed noisy report

All expressions are evaluated on the original probability law. The
test may depend on the full observed array and the configuration. -/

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

variable {I E : Type} [Fintype I] [MeasurableSpace E] {ν : Grid.Law}
    {S : I × Fin 2 → Observable} {F : SpinConfiguration 2 → E}

def post (ν : Grid.Law) (S : I × Fin 2 → Observable) (y : Noise I) :
    Measure (SpinConfiguration 2) :=
  Heat.post ν.toMeasure (table S) 1 y

def lawAt (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) :
    Kernel (Noise I) (SpinConfiguration 2) := by
  refine ⟨post ν S,?_⟩
  have hm := measurable_image (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hS (y := id) measurable_id (F := fun _ => id) measurable_snd
  simp only [image,Measure.map_id,id_eq] at hm
  exact hm

instance lawAt_markov (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) :
    IsMarkovKernel (lawAt ν hS) :=
  ⟨fun y => Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y⟩

theorem post_probability (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) (y : Noise I) :
    IsProbabilityMeasure (post ν S y) :=
  Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y

theorem average (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    {g : Noise I → SpinConfiguration 2 → ℝ}
    (hg : Test (Function.uncurry g) 1) :
    (∫ p, g (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ σ, g (output S p) σ ∂post ν S (output S p) ∂ν.toMeasure.prod (Grid.noise I) := by
  let f (p : SpinConfiguration 2 × Noise I) := g p.2 p.1
  have hf : Measurable f := hg.1.comp measurable_swap
  have hi : Integrable (fun p => f (p.1, output S p)) (ν.toMeasure.prod (Grid.noise I)) :=
    (hg.comp ((measurable_output hS).prodMk measurable_fst)).integrable _
  have he := (integral_sample hS (ν := ν) hf hi).2
  refine he.symm.trans (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun p => posterior_eq_integral ν hS (output S p)
    (g (output S p))

theorem by_section {U : Type} [MeasurableSpace U] {g : U → E → ℝ}
    (hg : Test (Function.uncurry g) 1) (u : U) : Test (g u) 1 :=
  hg.comp (measurable_prodMk_left (x := u))

theorem integrate_post {U : Type} [MeasurableSpace U] (ν : Grid.Law)
    (hS : ∀ u, Measurable (S u)) {y : U → Noise I} (hy : Measurable y)
    {g : U → SpinConfiguration 2 → ℝ} (hg : Test (Function.uncurry g) 1) :
    Test (fun u => ∫ σ, g u σ ∂post ν S (y u)) 1 := by
  let κ := (lawAt ν hS).comap y hy
  have hm := (hg.1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  exact ⟨hm,fun u => (by_section hg u).mean (κ u)⟩

theorem lawAt_map (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hF : Measurable F) (y : Noise I) :
    (lawAt ν hS).map F y = image ν S y F :=
  Kernel.map_apply _ hF _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
