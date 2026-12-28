module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition

/-! Two labelled positive endpoints and the excess six-point reading
at the marked negative end. The far positions are independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open NonGaussian Bridge Collision
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

def mixed (ν : State) (x x' u v y : Site) : ℝ :=
  Dipole.corr ν (evaluation x * evaluation x' / evaluation y ^ 2 *
    (evaluation v / evaluation u))

def excess (ν : State) (x x' u v y : Site) : ℝ :=
  mixed ν x x' u v y / 4 - twoPoint ν (v-u) * (fourPoint ν x x' y y / 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
end
