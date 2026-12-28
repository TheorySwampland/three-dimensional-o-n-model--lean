module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! The incident bonds of a box embed into every larger box with
the whole exterior wired. The response at the wired root therefore
dominates the one-arm estimate in the original lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_one response_comm)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed inclusion)
open Thermal.Length.Weak (response_eq_fixed)
open Thermal.Length.Weak.Exterior (edges)
open Thermal.Dose (arm)
open Thermal.Dose.Ghost (arm_eq vertex graph)

variable {d N : ℕ} {x : ↥(box N)}

theorem unpinned (hx : x.val ∈ box d) : x ∉ outside (d+1) N :=
  fun h => outside_iff.mp h hx

theorem wired_eq (hx : x.val ∈ box d) :
    response (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N))) 1
      none (some x) = fixed (freeGraph betaChi_pos.le (box N)) x (outside (d+1) N) := by
  rw [response_comm, ← response_eq_fixed, oneRoot, ite_eq_right (unpinned hx)]

private theorem endpoint (h : box d ⊆ box N) (i : ↥(box N)) :
    oneRoot (outside (d+1) N) i = Option.map (inclusion h) (vertex (box d) i.val) := by
  by_cases hi : i.val ∈ box d
  · rw [oneRoot, ite_eq_right (unpinned hi), vertex, dite_eq_left hi]
    rfl
  have hu : i ∈ outside (d+1) N := outside_iff.mpr hi
  rw [oneRoot, ite_eq_left hu, vertex, dite_eq_right hi]
  rfl

private theorem compare {V W E D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq W] (g : NonGaussian.Bridge.Graph V E)
    (G : NonGaussian.Bridge.Graph W D) (ι : V → W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) (x y : V) :
    response g 1 x y ≤ response G 1 (ι x) (ι y) := by
  rw [response_one, response_one]
  exact edges g G ι κ hl hr hJ _ _ (fun _ => rfl)

private theorem transmit {Λ Ω : Finset Site} (h : Λ ⊆ Ω)
    (hk : incidentBonds Λ ⊆ XY.Current.internalBonds Ω)
    (S : Finset ↥Ω)
    (he : ∀ i : ↥Ω, oneRoot S i = Option.map (inclusion h) (vertex Λ i.val))
    (u : ↥Λ) :
    response (graph Λ betaChi_pos.le) 1 (some u) none ≤
      response (identify (freeGraph betaChi_pos.le Ω) (oneRoot S)) 1 (some (inclusion h u)) none :=
  compare (graph Λ betaChi_pos.le) (identify (freeGraph betaChi_pos.le Ω) (oneRoot S))
    (Option.map (inclusion h)) (inclusion hk)
    (fun e => he ((freeGraph betaChi_pos.le Ω).left (inclusion hk e)))
    (fun e => he ((freeGraph betaChi_pos.le Ω).right (inclusion hk e)))
    (fun _ => le_rfl) (some u) none

theorem arm_le_fixed (hN : d+1 ≤ N) (hx : x.val ∈ box d) :
    arm betaChi (box d) x.val ≤ fixed (freeGraph betaChi_pos.le (box N)) x (outside (d+1) N) := by
  have h := Critical.Cut.box_subset (show d ≤ N by omega)
  have hk := (XY.Current.Packing.incident_box d).trans
    (XY.Current.internal_mono (Critical.Cut.box_subset hN))
  let u : ↥(box d) := ⟨x.val,hx⟩
  have ht := transmit h hk (outside (d+1) N) (endpoint h) u
  rw [arm_eq] at ht
  rw [← wired_eq hx, response_comm]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
