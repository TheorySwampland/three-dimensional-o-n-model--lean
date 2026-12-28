module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Far

/-! # Total variation as a function of the retained plan

The joint spin law in two finite windows and the product of its two
marginals are evaluated under the very same posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)
open Endpoint

variable {I U : Type} [Fintype I] [MeasurableSpace U]

theorem tv_test (ν : Grid.Law) {S : U → I × Fin 2 → Observable}
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2) (A B : Finset Site) :
    Test (fun u => tv ν (S u) A B) 2 := by
  let Y (p : U × Source I) := output (S p.1) p.2
  have hy : Measurable Y := Measurable.of_eval fun c =>
    ((hS c).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply c).comp measurable_snd.snd)
  let P (p : U × Source I) := post ν (S p.1) (Y p)
  have hm : Measurable P := by
    have hh := Distance.image_measurable (S := fun p : U × Source I => S p.1)
      (P := fun _ => ν) (Kernel.const _ ν.toMeasure) (fun _ => rfl)
      (fun i => (hS i).comp (measurable_fst.fst.prodMk measurable_snd))
      hy (F := fun _ => id) measurable_snd
    simp only [image,Measure.map_id] at hh
    exact hh
  let κ : Kernel (U × Source I) (SpinConfiguration 2) := ⟨P,hm⟩
  have : IsMarkovKernel κ := ⟨fun p => post_probability ν
    (S := S p.1) (fun i => (hS i).comp measurable_prodMk_left) (Y p)⟩
  let μ := ν.toMeasure.prod (Grid.noise I)
  have hv := gap_kernel κ A B
  exact ⟨(hv.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun u => (hv.comp (measurable_prodMk_left (x := u))).mean μ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
