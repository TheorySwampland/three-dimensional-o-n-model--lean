module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Cartesian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point

/-! Every scaled conformal endpoint of an active zero-mass
family has the full first odd charge coefficient. The shell argument
uses one extracted sequence and imposes no uniqueness on other limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

open Reheat (componentKernel)
open Stress.Fusion.Odd (Full)

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ η c C : ℝ}

theorem full (hg : Reheat.Growth η c C) (hη : 0 < η) (hc' : 0 < c)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ) :
    Full (componentKernel Q) Δ := by
  obtain ⟨ν,z,a,u,ha⟩ := sample hg hη hc' hS hQ ht hl hu hc
  obtain ⟨_,_,_,h⟩ := hQ
  obtain ⟨_,_,_,_,hk,_,_⟩ := h.canonical hS ht
  exact ha.full hc (fun m l y hy => (hk m l y hy).continuousAt) (by linarith only [hl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
