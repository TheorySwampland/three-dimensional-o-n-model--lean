module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Term.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reserve

/-! The local geometric reserve pays for the exact ordinary subset, for each vacated stopped position, and for the future reserve. The bound holds before summing over the choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y Z M : Finset Site}

set_option maxHeartbeats 1200000

open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (coreSites pull)
open Precision.Circuit.Transmit (Scope target)
open Precision.Circuit.Board (available vacant)
open Precision.Raise (Touched)
open Translation.Packet (mem_packets)
open Turn
open Real (exp)
variable [Fintype B] {C : Course F B m a u r H δ} {p : Marked}
local notation "v₀" => r*(1/2+δ)
local notation "J" => zone m C.width
local notation "U₀" => Join.held A j V
local notation "M₀" => parents A j V
local notation "P₀" => target m (parents A j V) p
local notation "I₀" => Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)
local notation "R₀" => options m (C.area (j+1) \ parents A j V) p

open Acceleration.Register (size)
open Precision.Circuit.Roster (Core)

namespace Step

variable (s : Step C A N j V p)
    (e : ↥(options m (C.area (j+1) \ parents A j V) p))
local notation "W₀" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)

include s in
theorem geometry (hc : Core H J) (hb : 2 ≤ W₀) :
    ((Join.changed (sites A j) V e.val).card:ℝ) + (Join.ordinary J I₀ V e.val).card +
        Join.credit J A N (j+1) P₀ ≤
      Join.credit J A N j V + Join.allowance H J * (size p.1:ℝ) := by
  have h₀ := Join.advance (Y:=P₀) (I:=I₀) (p:=p) (U:=V) (v:=e.val)
    (S:=C.pieces j) s.regular s.apart C.scheme.geometry hc hb s.time s.attach
    (mem_packets.mp s.compatible).2 (Regroup.mem_options.mp e.property).1 rfl rfl
  refine le_trans ?_ h₀
  exact add_le_add_left (add_le_add_right
    (Nat.cast_le.mpr (card_le_card sdiff_subset)) _) _

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
