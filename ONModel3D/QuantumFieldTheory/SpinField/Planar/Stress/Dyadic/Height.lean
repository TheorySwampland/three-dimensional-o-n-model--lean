module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Nets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Public
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Separation

/-! # Stationary private heights on real Gaussian grids

The typical sample of either grid has its physical offset uniform in
the root cell, with independent orientation and private height marks.
The equality includes the cell intensity of the chosen grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

theorem Palm.map {Ω I Ξ Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSpace Ξ] [MeasurableSpace Υ]
    {μ : Measure Ω} {S : Ω → Finset I} {ρ : ℝ}
    {π : ProbabilityMeasure Ξ} {record : Ω × I → Ξ} (h : Palm μ S ρ π record)
    {τ : ProbabilityMeasure Υ} {f : Ξ → Υ}
    (hf : MeasurePreserving f π.toMeasure τ.toMeasure) :
    Palm μ S ρ τ (f ∘ record) :=
  ⟨h.measurable,h.positive,(hf.smul_measure (ENNReal.ofReal ρ)).comp h.law⟩

namespace Nets

theorem palm_publicPlan (N : Nets) (b : Bool) :
    Palm law.toMeasure (fun ω => (N.labels ω 0).filter fun i => i.1 = b)
      ((N.k : ℝ)^3 * (N.length b)⁻¹^3) (Grid.Net.law (Grid.heights N.k N.D))
      (publicPlan b ∘ N.record b) :=
  (N.originLaw b).map (preserving_publicPlan N.k N.D b)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
