module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Turn

/-! # Uniform scalar-field control from bounded twist -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open NonGaussian

theorem control {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, Control ν C := by
  obtain ⟨C, _, hb⟩ := field_bounds hν ht
  exact ⟨C, hb, fun s _ => halfTurn hν s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
