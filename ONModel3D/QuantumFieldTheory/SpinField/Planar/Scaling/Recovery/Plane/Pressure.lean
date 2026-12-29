module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Asymptotic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform critical pressure jumps for the even cubes and the diagonal heat input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

open StatisticalMechanics.Cylinder

theorem bounded_jump :
    ∃ C : ℝ, ∀ L : ℕ+, Even L.val → 32 ≤ L.val → |Excess.jump 2 L betaChi| ≤ C := by
  obtain ⟨K,hK,hc⟩ := comparisons Current.bounded_twist
  exact ⟨_,jump_abs_bound hK hc⟩

theorem critical : Skew.Input 2 betaChi (Excess.bulk 2 betaChi) :=
  asymptotic (comparisons Current.bounded_twist)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
