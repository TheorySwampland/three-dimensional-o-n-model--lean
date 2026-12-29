module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica

/-! An oriented two-copy matrix entry. The two factors in its middle
column may carry different charge words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open MeasureTheory StatisticalMechanics.PhaseDiagram
open XY (Charge)

namespace Compute

variable {G : Type} [CommGroup G] (c : G → ℝ)

def pair (P Q : G) := (c (P*Q) + c (P/Q)) / 2

def triple (P Q r : G) := (pair c (P*Q) r + pair c (P/Q) r) / 2

def entry (P Q r s : G) :=
  (triple c P Q r * c s + triple c P Q s * c r -
    pair c P r * pair c Q s - pair c P s * pair c Q r) / 2

end Compute

variable (ν : Collision.State) (P Q r s : Charge Site)

def pair := Compute.pair (NonGaussian.Dipole.corr ν) P Q

def triple := Compute.triple (NonGaussian.Dipole.corr ν) P Q r

def entry := Compute.entry (NonGaussian.Dipole.corr ν) P Q r s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
