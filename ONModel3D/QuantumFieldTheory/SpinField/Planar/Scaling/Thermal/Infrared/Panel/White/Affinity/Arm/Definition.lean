module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Marginal

/-! The loss on one side is the probability of the double crossing in each component, at the same temperature as the ambient free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap.Arm (BondState)
open Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Bad)

open Classical in
def loss (β : Length.Band) (Λ A U B : Finset Site) : ℝ :=
  ∑ ω : BondState A with Bad U B ω, Rewire.probability β (XY.freeLaw β Λ) ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
end
