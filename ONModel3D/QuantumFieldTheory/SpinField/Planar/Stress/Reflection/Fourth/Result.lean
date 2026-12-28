module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band

/-! # Simultaneous outer-cut and inner-cut estimates above degree two -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem cutAndTail (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 2 < a ∧ CutControl ν a ∧ TailControl ν a :=
  Arm.Band.jointAll.control hν ht

theorem fourthAndTail (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 2 < a ∧ Fourth ν a ∧ TailControl ν a := by
  obtain ⟨a, ha, hcut, htail⟩ := cutAndTail hν ht
  exact ⟨a, ha, hcut.fourth hν, htail⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
