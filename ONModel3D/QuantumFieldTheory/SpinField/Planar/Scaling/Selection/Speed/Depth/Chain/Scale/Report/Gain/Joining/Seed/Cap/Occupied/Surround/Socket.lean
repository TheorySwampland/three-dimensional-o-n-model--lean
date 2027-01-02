module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Enclosed

/-! The reflected ordinary word can be placed in the socket of each exterior station after freezing all others. -/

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

open Letter.Period.Magnetic.Recovery (Exterior Outside apart_move)
open Letter.Period.Magnetic.Recovery.Full (apart)
open Letter.Period.Magnetic.Placement (legal_place tuned_place)
open Letter.Period.Magnetic.Initial.Place (omitAt)
open Mark.Tree (mem_nodes)

theorem Enclosed.socket (h : Enclosed G c d W) (hd : 0 < d)
    (hZ : ∀ z ∈ Z, d ≤ ‖z-c‖) (hL : Inside Z B L)
    (hA : 1 ≤ G.protect) (hq : 0 ≤ u) (x : Fin n → Local G u) (i : Fin n) :
    Letter.Period.Magnetic.Recovery.Exterior G u (socket L x i W) := by
  have hw := Plane.retained_clear hA hd hZ hL (omitAt x i)
  have hv : Letter.Period.Magnetic.Initial.Place.Valid G (others L x i W) :=
    h.fit hw ⟨(L.assemble (omitAt x i)).property.1,(L.assemble (omitAt x i)).property.2.1⟩
  obtain ⟨m,hm⟩ := L.period i
  have ht : (undo (frame L i)).2.val = G.period^(-m) := by rw [zpow_neg,← hm]; rfl
  refine ⟨⟨legal_place _ _ hv.1,tuned_place _ _ ht hv.2⟩,fun j => ?_⟩
  let a := (others L x i W).2 j
  change Letter.Period.Magnetic.Recovery.Outside G u (act (undo (frame L i)) a)
  rcases (mem_others L x i W a).mp (mem_nodes.mpr ⟨j,rfl⟩) with ha|⟨k,hk,ha⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp ha
    rw [← he]
    exact apart_move (h.remote hd hZ hL hq i t)
  exact apart_move (Letter.Period.Magnetic.Recovery.Full.apart L x i ha (L.apart i k hk.symm)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
