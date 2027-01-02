module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Weaken
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Socket
import Mathlib.Tactic.Linarith

/-! Separate an interior ordinary word from each occupied slot, including slots close to a displaced hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Place (Invariant Valid act)
open Letter.Period.Magnetic.Recovery.Full (socket frame others mem_others socket_nodes)
open Precision.Visit (Same)
open QFTInfra.Foundation (Point)
open Slot (Local Mass point)
open Occupied.Exterior (Inside)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {θ : Wide} {o : G.Tables}
    {c : Point 2} {u b r d B : ℝ} {n : ℕ} {Z : Set (Point 2)}
    {w W : Network.Flow.Family} {hA : 1 ≤ G.protect} {hu : u < 1/2}
    {L : Layout G u b n}

structure Enclosed (G : Frame κ) (c : Point 2) (d : ℝ) (W : Network.Flow.Family) : Prop where
  valid : Letter.Period.Magnetic.Initial.Place.Valid G W
  inside : ∀ i, ‖(W.2 i).center-c‖ + G.protect * (W.2 i).last G.ratio.val < d

namespace Enclosed

variable (h : Enclosed G c d W)

include h

theorem disjoint (hw : Plane.Clear G c d w) : Mixed.Terminal.Separate G W w := by
  intro i j
  refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
  have ht := norm_sub_le_norm_sub_add_norm_sub (w.2 j).center (W.2 i).center c
  rw [norm_sub_rev (w.2 j).center (W.2 i).center] at ht
  linarith only [h.inside i,hw j,ht]

theorem fit (hw : Plane.Clear G c d w) (hv : Letter.Period.Magnetic.Initial.Place.Valid G w) :
    Letter.Period.Magnetic.Initial.Place.Valid G (Flow.join W w) :=
  ⟨(h.disjoint hw).legal h.valid.1 hv.1,Slot.tuned_join G h.valid.2 hv.2⟩

theorem remote (hd : 0 < d) (hZ : ∀ z ∈ Z, d ≤ ‖z-c‖) (hL : Inside Z B L)
    (hq : 0 ≤ u) (i : Fin n) (j : Fin W.1) :
    (L.scale i).val*u + G.protect * (W.2 j).last G.ratio.val ≤
      ‖(W.2 j).center-L.center i‖ := by
  have hx := Plane.displacement (x := L.center i) hd
    (mul_nonneg (L.scale i).property.le hq) (fun z hz => hZ z (hL.points i z hz))
  have ht := norm_sub_le_norm_sub_add_norm_sub (L.center i) (W.2 j).center c
  rw [norm_sub_rev (L.center i) (W.2 j).center] at ht
  linarith only [ht,hx,h.inside j]

end Enclosed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
