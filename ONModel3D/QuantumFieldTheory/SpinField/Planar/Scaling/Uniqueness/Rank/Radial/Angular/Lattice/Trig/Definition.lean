module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square.Definition

/-! Real magnetic characters and their two-replica products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

abbrev Angle := C(Site → Circle,ℝ)

abbrev DoubleAngle := Replica.Reading Site

def tensor (f g : Angle) : DoubleAngle :=
  ⟨fun z => f z.1 * g z.2,(f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

def test (p : XY.Charge Site) : Angle := XY.realTest p 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
