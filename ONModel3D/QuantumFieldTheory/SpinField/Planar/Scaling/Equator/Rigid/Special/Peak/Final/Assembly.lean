module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Result
import Mathlib.Tactic.NormNum

/-! The two estimates involving the observation radius are
applied on a common neighborhood. This choice precedes both
the time truncation and the choice of the small rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Equator.Quiet.Level (OnSource)
open Equator.Quiet.Level.Refined

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem assemble (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ P ∈ primaryLaws ν S p, OnSource hν hS hp P (fun G ξ _ _ => Cap.Polar.Charges G ξ)) :
    Outcome ν S p := by
  obtain ⟨s,hs⟩ := Pole.choose hν hS hp
  obtain ⟨V,ho,hv,h⟩ := Delay.Central.near s (max 4096 (Delay.shellOrder 100 + 10))
  let o := s.narrow V ho hv
  have h₁ : Delay.Central.Well o 4096 := h.reduce (le_max_left ..)
  have h₂ : Delay.Central.Well o (Delay.shellOrder 100 + 10) := h.reduce (le_max_right ..)
  have hd := Delay.physical o (β := 100) (by norm_num) (Delay.Central.physical o h₁)
    (Delay.Shell.result (n := Delay.shellOrder 100) h₂)
  have he := flux o (Far.physical o) (Pole.general (hs.narrow V ho hv)) (Seam.physical o)
    (Pressure.pressure h₁) hd
  exact Scene.apply_rates (prices hν hS hp hc) (Source.result o) he o.raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
