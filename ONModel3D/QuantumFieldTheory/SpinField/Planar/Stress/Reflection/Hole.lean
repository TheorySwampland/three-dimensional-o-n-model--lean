module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# Geometric truncation from the distant angular moment

The comparison on the inner wall, the exterior comparison, and the
hole defect are uniform in the observable. Consequently one radius
ratio and one amplitude suffice for every prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

theorem WallGate.Hole.JointBound.truncation {C σ : ℝ}
    (h : WallGate.Hole.JointBound C) (hC : 0 < C)
    (ht : Current.BoundedTwist) (hσ : σ < 1) : Truncation σ := by
  obtain ⟨A, hA, ha⟩ := WallGate.cost_inner ht
  exact (h.smallHole hC).truncation ⟨A, hA, eventually_atTop.mpr ⟨2, ha⟩⟩
    (WallGate.cost_outer ht) hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
