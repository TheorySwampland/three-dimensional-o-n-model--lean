module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Visited

/-! At the first requested height start the paid expansion from the actual empty history. The value still has its original physical numerator and denominator. -/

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

theorem initial_at (i : ℕ) :
    C.value ha g i (Stock.origin (C.area i) F (w₀) r C.η z) =
      C.ordinary i (waiting C.q C.kernel ha g i z) / C.pressure := by
  unfold value
  change (∑ _ : Unit, C.ordinary i (waiting C.q C.kernel ha g i z) / C.pressure) = _
  rw [Fintype.sum_unique]

include hu in
theorem restart {i : ℕ} (hi : i ≤ N) (hs : ∀ j < i, sites A j = ∅) :
    C.history ha g hc z i i ∅
      (C.source (C.area 0) (waiting C.q C.kernel ha g 0 z) / C.pressure)
      (C.quietValue ha g hc z i) := by
  rw [C.advance_prefix ha g h b hc z hu hi hs]
  exact ⟨_,.start,(C.initial_at ha g z i).symm,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
