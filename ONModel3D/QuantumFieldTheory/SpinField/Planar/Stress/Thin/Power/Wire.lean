module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Definition

/-! # Relative first moment of two separately wired sets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

open Scaling.Thermal.Ring.Patch

def wire (Ω S T : Finset Site) : ℝ :=
  τ (Bridge.freeGraph NonGaussian.Threshold.betaChi_pos.le Ω) (region Ω S) (region Ω T)

theorem wire_nonneg (Ω S T : Finset Site) : 0 ≤ wire Ω S T :=
  Scaling.Thermal.Ring.Patch.nonneg _ _ _

theorem wire_le_one (Ω S T : Finset Site) : wire Ω S T ≤ 1 :=
  Scaling.Thermal.Ring.Patch.le_one _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
