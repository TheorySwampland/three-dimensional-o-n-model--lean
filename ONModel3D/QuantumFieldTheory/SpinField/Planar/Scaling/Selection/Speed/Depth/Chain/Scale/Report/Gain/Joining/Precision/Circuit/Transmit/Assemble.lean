module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Complete

/-! The retained packet and all free and activated components together preserve the exact signed graph on the set of visible fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "D₀" => together p c v w
local notation "I₀" => Roster.line J Z p c v w
local notation "E₀" => labels H U
open Network Network.Flow Calibration
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Report (zone)
open Exterior (Reading Separation)
open Board (focus)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)
open Circuit.Action (Port Rendered bundle moved)
open Roster (ordinary)
variable (η : Wide)
local notation "J₀" => zone m t
local notation "X₀" => retained (zone m t) Z p v
local notation "S₀" => Roster.rest U (Roster.line (zone m t) Z p c v w)
local notation "e" => (Packet.enumerate (And.right (mem_packets.mp ht)))

def assemble (z : Action.Input F u (r*(1/2+δ)) r B) :=
  focus g l η (s.next hp) ht
    (anchor s hp v g l η J₀ z)
    (fun i => remote c w g l η J₀ (e i) z)
    (fun j => Action.child g l η ((C₀).equivFin.symm j).val b z)

include s hp ht in
theorem render_all (hj : Roster.Core H (zone m t)) :
    Rendered g η (moved F m)
      (bundle D₀ (vacant U B D₀) \ (S₀).image Port.letter)
      (assemble s hp ht c v w g l b η) := by
  have hl := s.ledger g.geometry hj hp ht c v w
  have hn := Mask.checked (s.already J₀ p v) (Roster.used_near p v)
    ((mem_packets.mp hp).2.mono (mem_options.mp v.property).1)
  let a := anchor s hp v g l η J₀
  let d := fun i : ↥T => remote c w g l η J₀ i (B := B)
  let u' := fun j : ↥(C₀) => Action.child g l η j.val b (B := B)
  exact Action.complete g l η (s.next hp) ht (root := a) (row := d) (free := u')
    hl hn (far_tracks c w J₀) (render s hp v g l η J₀) (render_remote c w g l η J₀)
    (fun j => Action.render_child g l η j.val b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
