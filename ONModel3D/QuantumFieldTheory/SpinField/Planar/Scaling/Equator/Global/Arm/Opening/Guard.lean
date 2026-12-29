module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! # The narrow column of the measured disk

In the free cubes at the threshold, a thin column through the disk has
small averaged quantum information with all angles at a fixed distance,
after the two caps outside the column are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory
open NonGaussian (betaChi)
open Plane (layer record)

/-- Only the column without any record remains to be estimated. -/
theorem narrow_of_thin {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Thin ν) : Narrow layer record :=
  join hν ht (slit hν (dense hν)) Prior.Sheet.moment Prior.small_bound

/-- The narrow column in the free cubes at the threshold. -/
theorem narrow_layer : Narrow layer record :=
  have h := NonGaussian.Threshold.free_at_chi
  narrow_of_thin h (thin_of_germ h (germ h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
