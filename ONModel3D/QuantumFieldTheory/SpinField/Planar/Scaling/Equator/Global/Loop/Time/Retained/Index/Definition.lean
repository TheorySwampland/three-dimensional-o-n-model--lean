module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Resolution of the polygon and its retained angular opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Index

def sides (Q w : ℝ) : ℕ := ⌈Q*w^(-8:ℝ)⌉₊

def opening (n : ℕ) : ℝ := (n:ℝ)^(-6:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Index
end
