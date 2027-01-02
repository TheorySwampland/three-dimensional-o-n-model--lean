module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Inventory

/-! Reassemble the exterior active component with its true child locations and the same compressed output support. -/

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
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)

theorem far_packet (i : ↥T) : Packet H (w i).val :=
  (Draw.mem_choices.mp (c i).property).2.1.1.mono (mem_options.mp (w i).property).1

theorem far_tracks (J : Finset (Grid m)) (i : ↥T) :
    Mask.Tracks (far J c w i) ∅ (w i).val :=
  Mask.checked (empty_subset _) subset_union_left (far_packet c w i)

include g in
theorem projection (i : ↥T) : Fits m u r δ i.val (w i).val := by
  refine Eq.mp (congrArg (fun Y => Fits m u r δ Y (w i).val) (Draw.output_choice c i)) ?_
  exact places g (Draw.mem_choices.mp (c i).property).2.1.1 (mem_options.mp (w i).property).1
    (c i).val.2

def remote (η : Wide) (J : Finset (Grid m)) (i : ↥T)
    (x : Action.Input F u (v₀) r B) : Space F (v₀) r i.val :=
  Action.component g l η (far_packet c w i) (Raise.child_free J _ _)
    (projection c w g i) (Raise.child_cover J _ _) x

theorem render_remote (η : Wide) (J : Finset (Grid m)) (i : ↥T) :
    Action.Rendered g η (Action.moved F m)
      (Mask.part (far J c w i) ∅ (w i).val) (remote c w g l η J i (B := B)) := by
  rw [Mask.loose (X := far J c w i) (Raise.child_free J i.val (w i).val) rfl]
  exact Action.render_component g l η (far_packet c w i) (Raise.child_free J _ _)
    (projection c w g i) (Raise.child_cover J _ _)

variable {C : Type} (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u) (pad : C)

theorem remote_data (η : Wide) (J : Finset (Grid m)) (hB : B ⊆ U) (i : ↥T)
    (hX : far J c w i ⊆ U) (x : Words C U) :
    remote c w g l η J i (Action.data hB old d W x pad) =
      Board.body g l η d W J (Draw.mem_choices.mp (c i).property).2.1
        (Draw.output_choice c i) (w i) (Roster.pull hX x) :=
  Action.component_data g l η (far_packet c w i) (Raise.child_free J _ _)
    (projection c w g i) (Raise.child_cover J _ _) hB old d W x pad hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
