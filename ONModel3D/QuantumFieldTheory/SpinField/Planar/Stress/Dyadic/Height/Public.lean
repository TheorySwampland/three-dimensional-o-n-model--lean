module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Nets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard

/-! # Public marginal of either member of a two-grid sample

After forgetting priorities and the opposite grid, the orientation is
still Haar, independently of the retained offset and height field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

def publicPlan (b : Bool) (ω : Sample) : Point 2 × SpinGroup 3 × Height.Label :=
  ((side ω b).1.1,ω.1,(side ω b).1.2)

theorem preserving_publicPlan (k : ℕ) (D : ℝ) (b : Bool) :
    MeasurePreserving (publicPlan b) law.toMeasure (Grid.Net.law (Grid.heights k D)).toMeasure := by
  let μ := (uniformGroup 3).toMeasure
  let ν := offsetLaw.toMeasure
  let η := Height.law.toMeasure
  let ρ := Height.orderedLaw.toMeasure
  have : SFinite η := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite ρ := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have h : MeasurePreserving
      (fun p : Height.Ordered × Height.Ordered => (if b then p.2 else p.1).1)
      (ρ.prod ρ) (ν.prod η) := by
    have hu : MeasurePreserving (fun v : Height.Ordered => v.1) ρ (ν.prod η) :=
      measurePreserving_fst
    cases b
    · exact hu.comp measurePreserving_fst
    · exact hu.comp measurePreserving_snd
  have h₁ := (MeasurePreserving.id μ).prod h
  have h₂ := (measurePreserving_prodAssoc μ ν η).symm _
  have h₃ : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc ν μ η).comp
    ((h₃.prod (MeasurePreserving.id η)).comp (h₂.comp h₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
