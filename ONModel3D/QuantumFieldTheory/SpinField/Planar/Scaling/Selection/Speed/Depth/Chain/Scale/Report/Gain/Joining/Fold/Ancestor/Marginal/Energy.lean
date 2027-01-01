module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Potential


/-! Use the original finite extensive sum at every degree. The coefficient indexed by k in the evolution occupies degree k + 1 in the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal

open Finset PowerSeries WordJet
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain
open scoped Classical

variable {A : Type} (H : ℕ → Update.Layers A) (s : ℕ) (y : Word A s)

def energySeries : Direction := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => Carrier.energy (H k) s y

theorem energy_zero : constantCoeff (energySeries H s y) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,energySeries,coeff_mk]

theorem energy_succ (k : ℕ) :
    coeff (k+1) (energySeries H s y) = Carrier.energy (H k) s y := by
  rw [energySeries,coeff_mk]

def weight : Direction := Shield.tilt (energySeries H s y)

theorem weight_one : constantCoeff (weight H s y) = 1 :=
  Shield.tilt_unit (energy_zero H s y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal
end
