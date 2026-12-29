module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Kelvin

/-! Apply the same unit-sphere inversion to the two legs of the magnetic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Stress.Multiple.Expansion.Window (kelvin)

def inverted (Δ : ℝ) (H : Thermal.Infrared.Dipole) : Thermal.Infrared.Dipole :=
  (kelvin Δ H.1, kelvin Δ H.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
