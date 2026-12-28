module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole

/-! # Uniform parity-preserving truncation from the twist bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem smallHole_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    WallGate.SmallHole := by
  obtain ⟨_, hC, h⟩ := WallGate.Hole.joint_bound hν ht
  exact h.smallHole hC

theorem truncation_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {σ : ℝ} (hσ : σ < 1) : Truncation σ := by
  obtain ⟨_, hC, h⟩ := WallGate.Hole.joint_bound hν ht
  exact h.truncation hC ht hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
