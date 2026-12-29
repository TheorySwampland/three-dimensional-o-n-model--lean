module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig.Definition

/-! The two orders contribute equally in a quadratic insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

def combo (p q : XY.Charge Site) : DoubleAngle :=
  (1/2:ℝ) • (tensor (test (p*q)) (test (p/q)) + tensor (test (p/q)) (test (p*q)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
