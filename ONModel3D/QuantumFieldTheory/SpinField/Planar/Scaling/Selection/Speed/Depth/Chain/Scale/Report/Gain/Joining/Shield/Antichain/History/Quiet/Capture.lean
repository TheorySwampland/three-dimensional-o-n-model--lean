module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Update

/-! Capture the newly observed letters in the old packet. The next empty branch then reads exactly that packet, even though it still carries the pruned labels. -/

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
open Precision.Circuit.Exterior (Reading)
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

variable [Fintype B] (C : Course F B m a u r H δ)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
local notation "w₀" => r*(1/2+δ)

open Turn
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (retained pull)
open Precision.Circuit.Transmit (Scope target resize branch)
open Precision.Circuit.Board (available)
open Stress.Fixed.Construction.Mesh.Root

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

variable (z : ↥L.nodes → B)

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hQ : ∀ X, Reading C.η o Letter.Period.Magnetic.Placement.empty (C.Q X))
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))

def capture :=
  ∑ i : D.Label, Board.part C.scheme C.length C.η (show V ⊆ V ∪ sites A j from subset_union_left)
    (D.prior i) (C.d j) C.W (C.Q (V ∪ sites A j))
    (fun x => g (stops A ha (captureWord subset_union_right (D.frozen i) x)))
    (empty_packet H _)

include hu hQ in
theorem capture_step :
    C.leading ha g (C.move hc D hj (p := Draw.empty) (empty_packet ..)) =
      C.capture ha g D := by
  have e := hu j hj
  let E := C.move hc D hj (p:=Draw.empty) (empty_packet ..)
  let β (i : E.Label) := Board.part C.scheme C.length C.η E.inside (E.prior i) (C.d (j+1))
    C.W (C.Q (C.area (j+1))) (fun _ => g (stops A ha (E.frozen i))) (empty_packet ..)
  refine Eq.trans (C.sum_nextStock (A:=A) (p:=Draw.empty) D subset_union_right
    (hc.scope D hj) (empty_packet ..) β) ?_
  unfold capture
  refine sum_congr rfl fun i _ => ?_
  let z₀ (x : Words B (V ∪ sites A j)) :=
    g (stops A ha (captureWord subset_union_right (D.frozen i) x))
  exact Prune.empty_step (hc.scope D hj) (empty_packet ..)
    (I := target m (parents A j V) Draw.empty ∩ Join.required (zone m C.width) A (j+1))
    inter_subset_left C.scheme C.length (D.prior i) (C.d j) (C.d (j+1)) C.W C.pad
    (C.kernel j) C.base C.η (C.cost j) e.invariant e.vacuum e.central e.old
    (C.Q _) (hQ _) (hQ _) z₀ e.next

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
