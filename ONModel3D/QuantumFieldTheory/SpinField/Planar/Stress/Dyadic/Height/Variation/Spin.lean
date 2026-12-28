module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! # Two ways to compare an old row

Far from the inserted sensor, use two spin windows on the retained
table. Near the inserted sensor, compare both tables to the true
exterior. The choice is made before averaging the refreshed heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Endpoint NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

/-- The sum of the two boundary budgets already includes both tables.
The deletion budget uses only the retained table. -/
def SpinTV (a : Bool) (ω : Sample) (k : Label) (d : ℝ) : Prop :=
  ∀ j : ↥(N.patch ω k),
    (∃ A : Finset Site, N.footprint r ω j ⊆ A ∧
      (∫ η, tv ν ((N.family W ν r ω k a (insert k (N.patch ω k))).signal
        (Height.level N.k N.D η)) A (cubeWall r) ∂Height.law.toMeasure) +
      (∫ η, tv ν ((N.family W ν r ω k a (N.patch ω k)).signal
        (Height.level N.k N.D η)) A (cubeWall r) ∂Height.law.toMeasure) ≤ d) ∨
    (∃ A B : Finset Site, N.footprint r ω j ⊆ A ∧ N.footprint r ω k ⊆ B ∧
      (∫ η, tv ν ((N.family W ν r ω k a (N.patch ω k)).signal
        (Height.level N.k N.D η)) A B ∂Height.law.toMeasure) ≤ d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
