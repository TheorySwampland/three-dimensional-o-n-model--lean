module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Covered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Fixed

/-! The physical magnetic derivative supplies the first chart together with its seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}


theorem general (hw : Well s) : General s := by
  obtain ⟨C,hC,k,N,ha⟩ := Spot.tracking hν
  refine ⟨1,⟨zero_lt_one,le_rfl⟩,1,le_rfl,fun r hr => ?_⟩
  filter_upwards [Visit.budget hr k] with γ h
  obtain ⟨D,hD,hd,hc⟩ := h.covered hw ha hC
  exact ⟨D,hD,h.fixed ha,hc,h.seam ha hC hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end
