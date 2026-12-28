module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Row

/-! # Conditional information between two true spin endpoints

The joint law and the product of its marginals are formed under the
same posterior. Swapping the two spin windows does not change the
relative entropy of the joint laws that also include the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {U : Type} [MeasurableSpace U]

def linked (κ : Kernel U (SpinConfiguration 2)) (A B : Finset Site) :
    Kernel U (Pattern 2 A × Pattern 2 B) :=
  κ.map fun σ => (read A σ,read B σ)

def apart (κ : Kernel U (SpinConfiguration 2)) (A B : Finset Site) :
    Kernel U (Pattern 2 A × Pattern 2 B) :=
  (κ.map (read A)).prod (κ.map (read B))

variable (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ]

instance linked_markov (A B : Finset Site) : IsMarkovKernel (linked κ A B) :=
  Kernel.IsMarkovKernel.map _ ((continuous_read A).measurable.prodMk (continuous_read B).measurable)

instance apart_markov (A B : Finset Site) : IsMarkovKernel (apart κ A B) := by
  have hm (C : Finset Site) : IsMarkovKernel (κ.map (read C)) :=
    Kernel.IsMarkovKernel.map _ (continuous_read C).measurable
  have := hm A
  have := hm B
  unfold apart
  infer_instance

omit [IsMarkovKernel κ] in
theorem linked_apply (A B : Finset Site) (u : U) :
    linked κ A B u = jointSpins (κ u) A B :=
  Kernel.map_apply _ ((continuous_read A).measurable.prodMk (continuous_read B).measurable) _

theorem apart_apply (A B : Finset Site) (u : U) :
    apart κ A B u = separateSpins (κ u) A B := by
  rw [apart,Kernel.prod_apply,Kernel.map_apply _ (continuous_read A).measurable,
    Kernel.map_apply _ (continuous_read B).measurable]
  rfl

omit [IsMarkovKernel κ] in
theorem linked_swap (A B : Finset Site) : (linked κ A B).map Prod.swap = linked κ B A := by
  apply Kernel.ext
  intro u
  rw [Kernel.map_apply _ measurable_swap,linked_apply,linked_apply,jointSpins,
    Measure.map_map measurable_swap ((continuous_read A).measurable.prodMk
      (continuous_read B).measurable)]
  rfl

theorem apart_swap (A B : Finset Site) : (apart κ A B).map Prod.swap = apart κ B A := by
  apply Kernel.ext
  intro u
  have : IsProbabilityMeasure ((κ u).map (read A)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read A).measurable.aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure ((κ u).map (read B)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read B).measurable.aemeasurable).mpr
      inferInstance
  rw [Kernel.map_apply _ measurable_swap,apart_apply,apart_apply,separateSpins,
    Measure.prod_swap]
  rfl

theorem swap_le (ρ : Measure U) [IsFiniteMeasure ρ] (A B : Finset Site) :
    klDiv (ρ ⊗ₘ linked κ B A) (ρ ⊗ₘ apart κ B A) ≤
      klDiv (ρ ⊗ₘ linked κ A B) (ρ ⊗ₘ apart κ A B) := by
  rw [← linked_swap κ A B,← apart_swap κ A B,Measure.compProd_map measurable_swap,
    Measure.compProd_map measurable_swap]
  exact klDiv_map_le _ _ (measurable_id.prodMap measurable_swap)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
