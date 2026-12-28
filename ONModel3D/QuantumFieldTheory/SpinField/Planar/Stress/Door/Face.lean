module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Definition

/-! Bounded unions of coordinate planes in the cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

/-- Each site lies on at least one of the listed coordinate planes. -/
def Flat (J : ℕ) (A : Finset Site) : Prop :=
  ∃ P : Finset (Fin 3 × ℤ), P.card ≤ J ∧ ∀ x ∈ A, ∃ p ∈ P, x p.1 = p.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
