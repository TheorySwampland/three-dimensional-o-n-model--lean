module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Visited
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Sum

/-! The all-empty continuation is one of the same attached histories. The new payment is extracted before choosing that history. -/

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

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

variable (z : ↥L.nodes → B)

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
    (hw : ∀ j < N, ∀ X, 0 < C.cost j X)

def nextRead (p : Marked) :=
  if hp : p.1 ∈ packets H (Board.available H (C.area j) V) then
    C.value ha g (j+1) (C.move hc D hj (p := p) hp) else 0

def nextBase (p : Marked) :=
  if hp : p.1 ∈ packets H (Board.available H (C.area j) V) then
    C.baseline ha g hc (C.move hc D hj (p := p) hp) else 0

theorem empty_base : C.baseline ha g hc D = C.nextBase ha g hc D hj Draw.empty := by
  have hp : Draw.empty.1 ∈ packets H (Board.available H (C.area j) V) := empty_packet ..
  rw [nextBase,dite_eq_left hp]
  exact C.baseline_step ha g hc D hj

include hu hw in
theorem payment :
    C.value ha g j D =
      ∑ p ∈ Draw.attached m H (C.pieces j) (parents A j V), Turn.Draw.price p.1 *
        ((∏ X ∈ p.1, C.cost j X) * if p.1 ∈ packets H (Board.available H (C.area j) V)
          then C.nextRead ha g hc D hj p else 0) := by
  have hf (i : D.Label) (x : Words B (V ∪ sites A j)) :
      Prune.Reads (A := C.area (j+1)) (Join.required (zone m C.width) A (j+1))
        (onward C.q C.kernel ha g subset_union_right (D.frozen i) x) := by
    exact Join.onward_required C.q C.kernel ha g C.area hc.regular hc.positions hc.full
      (fun n hn => (hu n hn).central) hc.finish hj subset_union_right (D.frozen i) x
  refine (C.advance_value ha g D subset_union_right (hc.scope D hj) h b
    (hc.positions _ hj) (hc.regular _ hj) (hu _ hj) hf (hw _ hj)).trans ?_
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ packets H (Board.available H (C.area j) V)
  · simp only [ite_eq_left hp,dite_eq_left hp,nextRead,move]
  simp only [ite_eq_right hp,dite_eq_right hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
