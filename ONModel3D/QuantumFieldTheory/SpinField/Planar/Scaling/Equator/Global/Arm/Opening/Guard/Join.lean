module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Reading

/-! # The narrow column from the slit and the free column

The two readings, the cubes at the crossing points and the passage to the
free cubes are combined. Only the two estimates in the infinite free state
and the entropy bound for small information enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory
open NonGaussian (betaChi)
open Plane (layer record)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem readings : Readings := fun _ _ _ _ _ _ _ hz hp hc hw hd hq hpc hwd hwq hdq =>
  Prior.Square.two_readings hz hw hd hq hp hc hpc hwd hwq hdq

theorem join (hν : IsFreeBoundaryState betaChi ν) (ht : Thin ν) (hs : Slit ν) (hm : Moment)
    (ha : Prior.Small) : Narrow layer record :=
  narrow readings (island hν hs hm ha) (tube hν (caps hν ht hs (corner hν)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
