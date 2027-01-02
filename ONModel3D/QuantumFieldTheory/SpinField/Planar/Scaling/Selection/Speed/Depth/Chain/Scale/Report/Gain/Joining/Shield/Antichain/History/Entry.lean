module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Price

/-! Apply the actual transfer to a single earlier history. The old graph is retained with its letters fixed before the new finite rule is averaged. -/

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

open Turn
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (retained pull)
open Precision.Circuit.Transmit (Scope target resize branch)
open Precision.Circuit.Board (available)
open Stress.Fixed.Construction.Mesh.Root
variable {p : Marked}
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hs : sites A j ⊆ Z)
    (s : Scope m (C.area j) (C.area (j+1)) V Z M)
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

local notation "J" => zone m C.width

open Calibration
open Precision.Circuit.Transmit (Update scaled)
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)

variable {γ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)

theorem one_step (h₂ : CoversLayer A (j+1) (C.area (j+1)))
    (hr : ∀ y, L.Regular (j+1) y)
    (hu : Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad (C.kernel j) C.base
      (C.area j) (C.area (j+1)) (C.Q (C.area j)) (C.Q (C.area (j+1))) (o := o))
    (hf : ∀ i : D.Label, ∀ x,
      Prune.Reads (A := C.area (j+1)) (Join.required J A (j+1))
        (onward C.q C.kernel ha g hs (D.frozen i) x))
    (hw : ∀ X, 0 < C.cost j X) (i : D.Label) :
    Board.read C.scheme C.length C.η D.inside (D.prior i) (C.d j) C.W (C.Q (C.area j))
        (waiting C.q C.kernel ha g j (D.frozen i)) / C.pressure =
      ∑ p ∈ Draw.attached m H (C.pieces j) M, Turn.Draw.price p.1 *
        ((∏ X ∈ p.1, C.cost j X) * if p.1 ∈ packets H (Board.available H (C.area j) V)
          then C.branchValue ha g D hs s p i else 0) := by
  have hc (y : ↥(C.area (j+1))) (d : ↥(box m)) : child m y.val d ∈ C.area j := by
    rw [s.full,mem_tile.mp (child_mem _ _ _)]
    exact y.property
  rw [funext (forward C.q C.kernel ha g C.pad hs s.stops h₂ hr hc (D.frozen i))]
  refine (Transmit.scaled s C.scheme C.length h b (D.prior i) (C.d j) (C.d (j+1)) C.W C.pad
    (C.kernel j) C.base (onward C.q C.kernel ha g hs (D.frozen i)) (C.cost j)
    C.pressure hu hw).trans ?_
  refine sum_congr rfl fun p _ => ?_
  have he := Prune.branch_eq (Join.required J A (j+1)) s C.scheme C.length
    (D.prior i) (C.d j) (C.d (j+1)) C.W C.pad (C.kernel j) C.base C.η (C.cost j)
    hu.invariant hu.vacuum hu.central hu.old (onward C.q C.kernel ha g hs (D.frozen i))
    (hf i) hu.next C.pressure p
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
