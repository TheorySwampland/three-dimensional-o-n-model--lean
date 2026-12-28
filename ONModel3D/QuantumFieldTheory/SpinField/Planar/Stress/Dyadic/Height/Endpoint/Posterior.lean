module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Projection

/-! # Conditional kernels retaining the complete true spin configuration

The common source includes the realized noises. An arbitrary additional
change to the prior can depend measurably on the same source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.FixedCenter.Five

variable {U I : Type} [MeasurableSpace U] [Fintype I]
    {P : U → Grid.Law} {S : I × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable}
    {q : U → Source I}

def posteriorKernel (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hq : Measurable q) : Kernel U (SpinConfiguration 2) where
  toFun u := Heat.post (P u).toMeasure (table S) 1 (output S (q u))
  measurable' := by
    have hm := measurable_image κ hκ hS ((measurable_output hS).comp hq)
      (F := fun _ => id) measurable_snd
    simp only [image,Measure.map_id,Function.comp_apply] at hm
    exact hm

instance posterior_markov (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hq : Measurable q) :
    IsMarkovKernel (posteriorKernel κ hκ hS hq) :=
  ⟨fun u => Heat.probability_post (P u).toMeasure (measurable_table hS) one_pos (output S (q u))⟩

theorem record_map (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (i : I) (b : Axis) (hq : Measurable q) :
    records κ hκ hS hV i b hq = (posteriorKernel κ hκ hS hq).map (record S V i b) := by
  apply Kernel.ext
  intro u
  rw [Kernel.map_apply _ (measurable_record hS hV i b)]
  rfl

omit [Fintype I] in
theorem record_depends {B : Finset Site} {i : I} {b : Axis}
    (hS : ∀ j, DependsOn (S (i,j)) (B : Set Site))
    (hV : ∀ j, DependsOn (V i b j) (B : Set Site)) :
    DependsOn (record S V i b) (B : Set Site) := by
  intro σ τ he
  exact funext fun j => Prod.ext (hS j he) (hV j he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
