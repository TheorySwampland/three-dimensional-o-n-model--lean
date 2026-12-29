module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition

/-! The free volume outside a hole in a large cube, at every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress.Fixed Stress.Fixed.Construction
open Critical MeasureTheory StatisticalMechanics

/-- Delete the cube of radius `4t`, keeping free edges on the remaining sites. -/
def outside (β : ℝ) (t R : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw β (box (4 * R) \ box (4 * t)) 0 (exterior 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
