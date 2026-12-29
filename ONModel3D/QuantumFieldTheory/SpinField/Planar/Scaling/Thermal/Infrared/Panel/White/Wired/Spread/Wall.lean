module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Wall
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! The incident bonds of a box embed into every larger box with
the whole exterior wired. The response at the wired root therefore
dominates the one-arm estimate in the original lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics PhaseDiagram
open Thermal.Length (in_band)
open NonGaussian.Bridge (freeGraph response response_one response_comm)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed inclusion)
open Thermal.Length.Weak (response_eq_fixed)
open Thermal.Length.Weak.Exterior (edges)
open Thermal.Dose (arm)
open Thermal.Dose.Ghost (arm_eq vertex)

variable {d N : ℕ} {x : ↥(box N)}

open Equator.Window.Ramp.Budget.Trial.Wired.Spread (unpinned endpoint compare)

variable (β : Length.Band)

private theorem transmit {Λ Ω : Finset Site} (h : Λ ⊆ Ω)
    (hk : incidentBonds Λ ⊆ XY.Current.internalBonds Ω)
    (S : Finset ↥Ω)
    (he : ∀ i : ↥Ω, oneRoot S i = Option.map (inclusion h) (vertex Λ i.val))
    (u : ↥Λ) :
    response (Thermal.Dose.Ghost.graph Λ (in_band β.property).1.le) 1 (some u) none ≤
      response (identify (freeGraph (in_band β.property).1.le Ω) (oneRoot S)) 1 (some (inclusion h u)) none :=
  compare (Thermal.Dose.Ghost.graph Λ (in_band β.property).1.le) (identify (freeGraph (in_band β.property).1.le Ω) (oneRoot S))
    (Option.map (inclusion h)) (inclusion hk)
    (fun e => he ((freeGraph (in_band β.property).1.le Ω).left (inclusion hk e)))
    (fun e => he ((freeGraph (in_band β.property).1.le Ω).right (inclusion hk e)))
    (fun _ => le_rfl) (some u) none

theorem arm_le_fixed (hN : d+1 ≤ N) (hx : x.val ∈ box d) :
    arm β (box d) x.val ≤ fixed (freeGraph (in_band β.property).1.le (box N)) x (outside (d+1) N) := by
  have h := Critical.Cut.box_subset (show d ≤ N by omega)
  have hk := (XY.Current.Packing.incident_box d).trans
    (XY.Current.internal_mono (Critical.Cut.box_subset hN))
  let u : ↥(box d) := ⟨x.val,hx⟩
  have ht := transmit β h hk (outside (d+1) N) (endpoint h) u
  rw [arm_eq] at ht
  have he : oneRoot (outside (d+1) N) x = some x := by rw [oneRoot,ite_eq_right (unpinned hx)]
  rw [← response_eq_fixed,he]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
