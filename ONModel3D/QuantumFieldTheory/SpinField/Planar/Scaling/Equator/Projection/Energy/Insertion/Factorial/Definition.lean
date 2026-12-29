module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The derivative budget at a fixed word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

def budget (A B : ℝ) (n i : ℕ) : ℝ :=
  A^n * (2*B)^(i+n) * (n:ℝ)^i * (i.factorial : ℝ)^(5/4:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
