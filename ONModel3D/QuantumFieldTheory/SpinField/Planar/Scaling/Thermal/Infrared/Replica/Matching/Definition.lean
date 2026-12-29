module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Dipole NonGaussian.Bridge.Arm
open Collision (State)

variable {ν : State} {I : Type} [Fintype I]

def charge (q : I → Bool) (x : I → Site) : XY.Charge Site :=
  ∏ i, if q i then XY.evaluation (x i) else (XY.evaluation (x i))⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching
end
