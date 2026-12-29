module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result

/-! # One scale table for the opposite contacts of a plane field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open MeasureTheory StatisticalMechanics
open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (he : Arm.Exterior (Arm.probe ν S p) (clusterLaws ν S p) (Plane.entropy ν)) :
    ∃ f, Arm.Table ν S p (Plane.entropy ν) f := by
  obtain ⟨_,_,hC,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hu := (exact_coarse hν).sublinear hs (Plane.box hν) hw hC
  have hj := he.joint (probe_trajectory hν hS hp) (exact_fine hν)
  exact Arm.finite_arms hν hS hp hs hu hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
