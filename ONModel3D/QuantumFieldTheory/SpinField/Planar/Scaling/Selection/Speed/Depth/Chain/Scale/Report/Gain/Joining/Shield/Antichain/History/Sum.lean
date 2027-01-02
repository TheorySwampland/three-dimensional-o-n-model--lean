module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Entry

/-! Collect the new alternatives as histories of the same marked support. Every child value is normalized by the original common pressure. -/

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

theorem advance_value (h₂ : CoversLayer A (j+1) (C.area (j+1)))
    (hr : ∀ y, L.Regular (j+1) y)
    (hu : Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad (C.kernel j) C.base
      (C.area j) (C.area (j+1)) (C.Q (C.area j)) (C.Q (C.area (j+1))) (o := o))
    (hf : ∀ i : D.Label, ∀ x,
      Prune.Reads (A := C.area (j+1)) (Join.required J A (j+1))
        (onward C.q C.kernel ha g hs (D.frozen i) x))
    (hw : ∀ X, 0 < C.cost j X) :
    C.value ha g j D =
      ∑ p ∈ Draw.attached m H (C.pieces j) M, Turn.Draw.price p.1 *
        ((∏ X ∈ p.1, C.cost j X) * if hp : p.1 ∈ packets H (Board.available H (C.area j) V)
          then C.value ha g (j+1) (C.nextStock D hs s hp) else 0) := by
  rw [value,sum_congr rfl (fun i _ => C.one_step ha g D hs s h b h₂ hr hu hf hw i),sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ packets H (Board.available H (C.area j) V)
  · simp only [ite_eq_left hp,dite_eq_left hp,← mul_sum,C.next_value]
  simp only [ite_eq_right hp,dite_eq_right hp,mul_zero,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
