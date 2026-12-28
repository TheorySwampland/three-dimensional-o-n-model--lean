module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Definition

/-! # Vanishing covariance mass of a family of pinning densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory StatisticalMechanics

/-- Vanishing displacement mass on compact sets, uniformly over the size
of a single block. The field is uncentred in the argument. -/
def ZeroMass (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : ℕ → Site → SpinConfiguration 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ (s q : ℕ), 1 ≤ s → Q ≤ q →
      ∑ i ∈ box q, (∫ σ, (H s 0 σ - 1) * (H s i σ - 1) ∂ν.toMeasure) ≤
        ε * (q : ℝ)^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
