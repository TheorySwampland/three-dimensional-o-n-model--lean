module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Spacetime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior

/-! Uniform data for the temperature band before the strip height, angle and clock are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator.Window.Pulse

structure Input : Prop where
  panels : ∃ C d : ℝ, Panels C d
  amplitude : Amplitude
  block : Sheet.Block
  unit : ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Length.Band, ∀ t : ℝ, Tube.arm (entropy β) 1 t ≤ K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
