module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Outcome
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Patch

/-! Fix the angular weight once. The estimates needed on a
particular primary law may be selected separately for that law,
while the weight and the physical trajectory are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Equator.Quiet.Level (OnSource)
open Equator.Quiet.Level.Refined

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ P ∈ primaryLaws ν S p, OnSource hν hS hp P (fun G ξ _ _ => Cap.Polar.Charges G ξ))
    : Prices hν hS hp := by
  obtain ⟨f,hf,_,hn,hs⟩ := Loop.exists_weight
  exact ⟨f,hf,hn,hs,fun P hP =>
    let he := Terminal.target (P := P) hν hS hp
    Bow.sourced hν hS hp hf hs hn (hc P hP) he (Coaxial.arcPrice hν hS hp he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
