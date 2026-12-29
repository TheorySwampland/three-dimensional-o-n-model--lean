module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Allowance

/-! Two-sided planar apertures with a bounded central graph and short
regular shoulders, in the free state at the susceptibility threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open StatisticalMechanics
open NonGaussian (betaChi)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

theorem estimates (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1) :
    Estimate (Plane.entropy ν) .affine (α/4) ∧ Estimate (Plane.entropy ν) .curved (α/32) := by
  have hg := Rim.bound hν le_rfl (by norm_num) ha
  obtain ⟨D,hD,hd⟩ := allowance hν hg
  exact two_shoulders (Plane.strip hν) (Plane.box hν).exterior
    (Plane.translation hν) (Plane.reflection hν) hd hD hα ha.le hg

theorem affine_bound (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1) :
    Estimate (Plane.entropy ν) .affine (α/4) :=
  (estimates hν hα ha).1

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1) :
    Estimate (Plane.entropy ν) .curved (α/32) :=
  (estimates hν hα ha).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
