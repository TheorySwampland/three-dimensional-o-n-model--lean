module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Translate the true annulus to the origin and keep every incident
bond. Contracting any outer set containing the entire next layer
dominates the original aligned harmonic, in every charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open StatisticalMechanics PhaseDiagram Finset
open NonGaussian.Bridge (freeGraph)
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Wired (mode)
open Thermal.Length.Weak (left mem_left)
open Thermal.Length.Weak.Exterior (edges)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (root)
open XY.Current (mem_internal internalBonds)
open Relay.Angle (vertex graph dipole Bond Vertex)

variable {s d N : ℕ} {o : Site} {B : Finset ↥(box N)}

private def shift (o : Site) (e : LatticeBond) : LatticeBond := (e.1-o,e.2)

private theorem shift_target (o : Site) (e : LatticeBond) :
    target (shift o e) = target e-o := by
  simp only [shift,target]
  abel

private theorem shift_box {x : Site} : x ∈ move o (box d) ↔ x-o ∈ box d := by
  simpa using (mem_move (Λ := box d) o (x-o))

local notation "C" => move o (box s)
local notation "V" => move o (box d) \ C

private theorem bond (hs : s ≤ d) (e : Bond C V) :
    shift o e.val ∈ internalBonds (box (d+1)) := by
  have hi : C ⊆ move o (box d) := map_subset_map.mpr (Critical.Cut.box_subset hs)
  have he : e.val ∈ incidentBonds (move o (box d)) := by
    simpa only [union_sdiff_of_subset hi] using e.property
  apply XY.Current.Packing.incident_box d
  rw [mem_incident,shift_target]
  rw [mem_incident] at he
  exact he.imp shift_box.mp shift_box.mp

private def includeBond (hs : s ≤ d) (hN : d+1 ≤ N) :
    Bond C V ↪ ↥(internalBonds (box N)) where
  toFun e := ⟨shift o e.val,XY.Current.internal_mono (Critical.Cut.box_subset hN) (bond hs e)⟩
  inj' := by
    intro e f h
    have h' : shift o e.val = shift o f.val := congrArg Subtype.val h
    have he : e.val.1 - o = f.val.1-o := congrArg Prod.fst h'
    have hf := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext (by simpa only [sub_add_cancel] using congrArg (· + o) he) hf)

private def lift (s : ℕ) (B : Finset ↥(box N)) (hN : d+1 ≤ N) :
    Vertex (move o (box d) \ move o (box s)) → Option (Option ↥(box N))
  | none => none
  | some none => some none
  | some (some x) => root (left s N) B
      ⟨x.val-o,Critical.Cut.box_subset (show d ≤ N by omega)
        (shift_box.mp (mem_sdiff.mp x.property).1)⟩

private theorem lift_vertex (hN : d+1 ≤ N)
    (hb : ∀ x : ↥(box N), x.val ∈ box (d+1) → x.val ∉ box d → x ∈ B)
    (x : Site) (hx : x-o ∈ box (d+1)) :
    root (left s N) B (⟨x-o,Critical.Cut.box_subset hN hx⟩) =
      lift s B hN (vertex C V x) := by
  by_cases hc : x ∈ C
  · rw [vertex,ite_eq_left hc,lift,root,ite_eq_left (mem_left.mpr (shift_box.mp hc))]
  rw [vertex,ite_eq_right hc]
  by_cases hv : x ∈ V
  · rw [dite_eq_left hv,lift]
  have hd : x-o ∉ box d := fun h => hv (mem_sdiff.mpr ⟨shift_box.mpr h,hc⟩)
  rw [dite_eq_right hv,lift,root,ite_eq_right (mt (shift_box.mpr ∘ mem_left.mp) hc),
    ite_eq_left (hb _ hx hd)]

theorem embed {β : ℝ} (hβ : 0 ≤ β) (μ : Plan.Scale.State) (o : Site) (j : ℕ) (hs : s ≤ d) (hN : d+1 ≤ N)
    (hb : ∀ x : ↥(box N), x.val ∈ box (d+1) → x.val ∉ box d → x ∈ B) :
    Relay.harmonic β μ (move o (box d)) (move o (box s)) j ≤
      mode (freeGraph hβ (box N)) (left s N) B j := by
  have hi := Relay.cube_inside o hs
  let g := graph (move o (box s)) (move o (box d) \ move o (box s)) hβ
  have hd := Relay.Angle.harmonic_eq hβ μ
    (show Disjoint (move o (box s)) (move o (box d) \ move o (box s)) from Finset.disjoint_sdiff) j
  have ht : Relay.harmonic β μ (move o (box d)) (move o (box s)) j =
      XY.fourier g.charge g.coupling (dipole (move o (box d) \ move o (box s)) ^ j) := by
    simpa only [Finset.union_sdiff_of_subset hi] using hd
  rw [ht]
  let G := identify (freeGraph hβ (box N)) (root (left s N) B)
  change XY.fourier g.charge g.coupling (dipole _ ^ j) ≤
    XY.fourier G.charge G.coupling ((XY.evaluation none / XY.evaluation (some none)) ^ j)
  rw [← XY.Current.fourier_inv g.charge]
  refine edges g G (lift (o := o) s B hN) (includeBond hs hN) ?_ ?_ (fun _ => le_rfl) _ _ ?_
  · intro e
    exact lift_vertex hN hb e.val.1 (mem_internal.mp (bond hs e)).1
  · intro e
    have hx := (mem_internal.mp (bond hs e)).2
    rw [shift_target] at hx
    have he : (freeGraph hβ (box N)).right (includeBond hs hN e) =
        ⟨target e.val - o,Critical.Cut.box_subset hN hx⟩ := Subtype.ext (shift_target o e.val)
    exact (congrArg (root (left s N) B) he).trans (lift_vertex hN hb _ hx)
  intro θ
  rw [dipole,← inv_pow,inv_div]
  simp only [ContinuousMonoidHom.pow_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
