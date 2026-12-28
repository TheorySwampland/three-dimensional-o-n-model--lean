module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition

/-! A finite interval with few sharp-box fourth deficits has a
growth rate strictly greater than three halves. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length (X)

def Quiet : Prop :=
  ∃ ε ζ C : ℝ, 0 < ε ∧ 0 < ζ ∧ ∀ i j : ℕ, i ≤ j →
    (count {v | ε ≤ Charge.gap (XY.freeState betaChi) (2^v)} i j : ℝ) ≤ ζ * ((j:ℝ)-i) →
    7/4 * ((j:ℝ)-i) ≤ Budget.dyadicLog (X betaChi) j - Budget.dyadicLog (X betaChi) i + C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
