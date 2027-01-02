module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Untouched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Before

/-! Advance the physical law through the untouched prefix of the tower. Neither the vacuum pressure nor the test is approximated on these layers. -/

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

variable [Fintype B] (C : Course F B m a u r H δ)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
local notation "w₀" => r*(1/2+δ)

open Turn Calibration
open Precision.Circuit.Transmit (Scope Update scaled first)
open Precision.Circuit.Board (available start)
open Precision.Circuit.Roster (lawsAt)
variable {γ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)

open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
open Recovery.Layer.Band.Tree (child child_mem)
variable (hc : C.Covered A N) (z : ↥L.nodes → B)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))

include hu hc in
theorem ordinary_step (hj : j < N) (hs : sites A j = ∅) :
    C.ordinary j (waiting C.q C.kernel ha g j z) =
      C.ordinary (j+1) (waiting C.q C.kernel ha g (j+1) z) := by
  have hh (y : ↥(C.area (j+1))) (d : ↥(box m)) : child m y.val d ∈ C.area j := by
    rw [hc.full j hj,mem_tile.mp (child_mem _ _ _)]
    exact y.property
  refine Eq.trans ?_ (C.unoccupied h b (hc.full j hj) (hu j hj) _)
  refine congrArg (C.ordinary j) (funext fun x => ?_)
  rw [waiting_next C.q C.kernel ha g (hc.positions _ hj) (hc.regular j hj) hh,
    freeze_unused hs,row_laws C.kernel C.pad]

include hu hc in
theorem advance_prefix {i : ℕ} (hi : i ≤ N) (hs : ∀ j < i, sites A j = ∅) :
    C.source (C.area 0) (waiting C.q C.kernel ha g 0 z) =
      C.ordinary i (waiting C.q C.kernel ha g i z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (ih (Nat.le_of_succ_le hi) (fun j hj => hs j (Nat.lt_succ_of_lt hj))).trans
      (C.ordinary_step ha g h b hc z hu hi (hs i (Nat.lt_succ_self _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
