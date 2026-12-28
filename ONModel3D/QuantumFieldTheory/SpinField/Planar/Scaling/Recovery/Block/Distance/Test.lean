module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Definition

/-! The bounded tests of the remote observation at a given mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

def Tests (B : ℕ → Set Site) (i : ℕ) (Y : SpinConfiguration 2 → ℝ) : Prop :=
  Measurable Y ∧ (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) ∧ DependsOn Y (B i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
