module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Tactic.Linarith

/-! # The ordinary leg between the exterior root and the auxiliary point

Embedding the aligned box adds every incident bond with its original
coupling. Additional bonds may be present on the exterior root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Weak.Exterior (edges)
open Thermal.Dose (arm)
open Thermal.Dose.Ghost (vertex arm_eq)
open NonGaussian.Bridge (response_comm response_one)
open XY.Current (internalBonds mem_internal)

variable {s d N : ℕ}

private def includePoint (hd : d ≤ N) (x : ↥(box d)) : ↥(box N) :=
  ⟨x.val,Critical.Cut.box_subset hd x.property⟩

private def includeEdge (hN : d+1 ≤ N) :
    ↥(incidentBonds (box d)) ↪ ↥(internalBonds (box N)) where
  toFun e := ⟨e.val,XY.Current.internal_mono (Critical.Cut.box_subset hN)
    (XY.Current.Packing.incident_box d e.property)⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun e : ↥(internalBonds (box N)) => e.val) h)

private theorem lift_vertex (hd : d ≤ N) (x : ↥(box N)) :
    oneRoot (outside (d+1) N) x =
      Option.map (includePoint hd) (vertex (box d) x.val) := by
  by_cases hx : x.val ∈ box d
  · rw [oneRoot,ite_eq_right (show x ∉ outside (d+1) N from fun hy => outside_iff.mp hy hx),
      vertex,dite_eq_left hx]
    rfl
  rw [oneRoot,ite_eq_left (show x ∈ outside (d+1) N from outside_iff.mpr hx),vertex,dite_eq_right hx]
  rfl

private theorem edge_left (hN : d+1 ≤ N) (e : ↥(incidentBonds (box d))) :
    (graph d N).left (includeEdge hN e) = Option.map (includePoint (show d ≤ N by omega))
      ((Thermal.Dose.Ghost.graph (box d) betaChi_pos.le).left e) :=
  lift_vertex (by omega : d ≤ N) ((freeGraph betaChi_pos.le (box N)).left (includeEdge hN e))

private theorem edge_right (hN : d+1 ≤ N) (e : ↥(incidentBonds (box d))) :
    (graph d N).right (includeEdge hN e) = Option.map (includePoint (show d ≤ N by omega))
      ((Thermal.Dose.Ghost.graph (box d) betaChi_pos.le).right e) :=
  lift_vertex (by omega : d ≤ N) ((freeGraph betaChi_pos.le (box N)).right (includeEdge hN e))

theorem arm_le (hN : d+1 ≤ N) (x : ↥(box N)) (hx : x.val ∈ box d) :
    arm betaChi (box d) x.val ≤ response (graph d N) 1 none (some x) := by
  let G := Thermal.Dose.Ghost.graph (box d) betaChi_pos.le
  let ι := Option.map (includePoint (show d ≤ N by omega))
  rw [← arm_eq betaChi_pos.le (⟨x.val,hx⟩ : ↥(box d)),response_comm _ _ none,
    response_one,response_one]
  exact edges G (graph d N) ι (includeEdge hN) (edge_left hN) (edge_right hN)
    (fun _ => le_rfl) _ _ (fun _ => rfl)

theorem floor {ν : State} {α C : ℝ} (h : Growth ν α C)
    (hd : 1 ≤ d) (hN : d+1 ≤ N) (x : ↥(box N)) (hx : x.val ∈ box d) :
    leg ν d ≤ 64 * C * response (graph d N) 1 none (some x) := by
  have h₀ : leg ν (8*d) / 2 ≤ arm betaChi (box d) x.val := by
    have hm : move 0 (box d) = box d := by
      ext i
      simpa only [zero_add] using mem_move (Λ := box d) 0 i
    simpa only [leg,hm] using
      Relay.arm_lower h.free (0 : Site) hd (show x.val ∈ move 0 (box d) by rwa [hm])
  have h₁ := h₀.trans (arm_le hN x hx)
  linarith only [Relay.eight_leg h hd,mul_le_mul_of_nonneg_left h₁ h.constant_pos.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
