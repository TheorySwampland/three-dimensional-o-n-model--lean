module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Definition

/-! # The uniform angular moment bound for two distant sources -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian
open scoped Topology

def JointBound (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ D B A : Finset Site, B ⊆ D → A ⊆ D →
    ∀ (x y : Site) (s r : ℕ), 1 ≤ s → 1 ≤ r →
      B ⊆ move x (box s) → A ⊆ move y (box r) →
      40 * max (s : ℝ) r ≤ dist x y →
      (∫ z, XY.re z * joint t D B A z ∂XY.uniform) ≤
        C * Real.sqrt ((s : ℝ) * r) / dist x y * ∫ z, joint t D B A z ∂XY.uniform

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
