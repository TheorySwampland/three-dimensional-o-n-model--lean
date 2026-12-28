module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.VariableRate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Control

/-!
# Both directions of the charged four-arm comparison

The same exponent controls deletion of the exterior in a punctured
volume and deletion of the core in the original state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℝ}

theorem Arm.Band.JointAll.bounds (h : Arm.Band.JointAll) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 2 < a ∧ Arm.Band.BoundAll a := by
  obtain ⟨σ, C, K, hσ, hC, _, hp, _⟩ := WallGate.Thin.power ht
  obtain ⟨P, hP, htail⟩ := Arm.Tail.collarTail_of_power (by linarith : 0 < σ) hC.le hp
  exact Arm.Band.exists_boundAll hp hσ hC.le h htail hP.le

theorem Arm.Band.BoundAll.control (h : Arm.Band.BoundAll a)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    CutControl ν a ∧ TailControl ν a :=
  ⟨h.basic.cutControl (Arm.uncoloredBound ht) hν ht, h.tailControl hν ht⟩

theorem Arm.Band.JointAll.control (h : Arm.Band.JointAll)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 2 < a ∧ CutControl ν a ∧ TailControl ν a := by
  obtain ⟨a, ha, hb⟩ := h.bounds ht
  exact ⟨a, ha, hb.control hν ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
