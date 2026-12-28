module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! # Uniform response of a small group of pins in any finite volume -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open NonGaussian

/-- A uniform bound on the standard twist cylinders gives the little-o
square-root bound for arbitrary finite volumes and arbitrary strengths. -/
theorem smallCross (ht : Current.BoundedTwist) : SmallCross :=
  (smallAxis Threshold.free_at_chi ht).smallCross Threshold.free_at_chi ht

/-- Strict gain at one or both ends from the standard cylinder bound. -/
theorem power (ht : Current.BoundedTwist) :
    ∃ σ C K : ℝ, 1/2 < σ ∧ 0 < C ∧ 0 < K ∧ PowerOne σ C K ∧ PowerCross σ C K :=
  (smallCross ht).power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
