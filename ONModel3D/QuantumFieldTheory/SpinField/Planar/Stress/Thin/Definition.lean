module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition

/-! # Uniform smallness of a distant wired response -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

/-- Uniform in the finite volume and in both sets of supported pins,
including a translated inner cube. The threshold depends only on η. -/
def SmallCross : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, 1 ≤ M ∧
    ∀ (s R : ℕ), 1 ≤ s → M * s ≤ R → ∀ (c : Site) (Λ S T : Finset Site),
      (∀ x ∈ S, ‖x - c‖ ≤ (s : ℝ)) → (∀ x ∈ T, (R : ℝ) ≤ ‖x - c‖) →
      Angle.UniformCross Λ S T (η * Real.sqrt ((s : ℝ) / R))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
