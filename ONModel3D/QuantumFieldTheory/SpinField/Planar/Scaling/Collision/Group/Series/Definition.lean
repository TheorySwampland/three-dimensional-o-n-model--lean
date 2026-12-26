module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Factorial

/-! The two orientations of a vertical edge have the same real weight.
Keeping their counts separate makes the first-order term an extraction
of a single label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open StatisticalMechanics.PhaseDiagram XY.Current

abbrev Counts (I : Type) := (I → ℕ) × (I → ℕ)
abbrev Payoff (I : Type) := (I → ℕ) → (I → ℕ) → ℝ

variable {I : Type} [Fintype I]

def rate (v : I → ℝ) (m : Counts I) : ℝ :=
  XY.Current.weight v m.1 * XY.Current.weight v m.2

def SummableAt (v : I → ℝ) (F : Payoff I) : Prop :=
  Summable (fun m : Counts I => rate v m * F m.1 m.2)

def mix (v : I → ℝ) (F : Payoff I) : ℝ :=
  ∑' m : Counts I, rate v m * F m.1 m.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
end
