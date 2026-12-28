module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union

/-! An arbitrary list of separated requests in the observed annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

variable {A : Finset Site}

abbrev Schedule := List (Fin 2 × Site × Site)

/-- All requested connections are realized by distinct monochromatic clusters. -/
def Links (ω : BondState A) : Schedule → Prop
  | [] => True
  | (i,x,y) :: l => connected ω i x y ∧
      (∀ a ∈ l, a.1 = i → ¬ connected ω i x a.2.1) ∧ Links ω l

open Classical in
def Many (μ : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    (s L : ℕ) (δ : ℝ) : Prop :=
  ∀ ρ : BondState A, ∀ l : Schedule,
    (∀ a ∈ l, a.2.1 ∈ cubeWall s ∧ a.2.2 ∈ cubeWall L) →
    (∑ ω ∈ fiber s L ρ with Links ω l, weight μ ω) ≤
      2 ^ count s L ρ * δ ^ l.length * mass μ s L ρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
