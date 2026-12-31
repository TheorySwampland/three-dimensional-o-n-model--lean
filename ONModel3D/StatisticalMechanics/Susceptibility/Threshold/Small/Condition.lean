module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary

/-! The two scalar inputs at a common inverse temperature. The arm
estimate is required only at the center of a cube. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian.Threshold (boxDensity)
open Planar.Scaling.Thermal.Dose (arm)

def Arm (β : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ R in atTop, arm β (box R) 0 ^ 2 ≤ C * boxDensity (XY.freeState β) R

def Density (β : ℝ) : Prop :=
  ∀ T : ℕ, ∃ c > (0 : ℝ), ∀ R : ℕ, 1 ≤ R → ∀ x ∈ box (T*R),
    c * boxDensity (XY.freeState β) R ≤ spinTwoPoint (XY.freeState β) x

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
