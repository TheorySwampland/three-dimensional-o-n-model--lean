module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Stock

/-! Evaluate all histories on the actual joint test, with the empty history reducing to a single physical-board measurement. -/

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

def pieces (j : ℕ) := labels H (C.area j)

def value (j : ℕ) (D : Stock B F (w₀) r L (C.area j) V) :=
  ∑ i : D.Label,
    Board.read C.scheme C.length C.η D.inside (D.prior i) (C.d j) C.W (C.Q (C.area j))
      (waiting C.q C.kernel ha g j (D.frozen i)) / C.pressure

def source (V : Finset Site) (f : Words B V → ℝ) :=
  Board.read C.scheme C.length C.η (empty_subset V)
    (fun _ : Words B ∅ => Acceleration.Support.point C.η (Acceleration.Support.unit F (w₀) r ∅))
    (C.d 0) C.W (C.Q V) f

theorem initial_value (z : ↥L.nodes → B) :
    C.value ha g 0 (Stock.origin (C.area 0) F (w₀) r C.η z) =
      C.source (C.area 0) (waiting C.q C.kernel ha g 0 z) / C.pressure := by
  change (∑ _ : Unit, C.source (C.area 0) (waiting C.q C.kernel ha g 0 z) / C.pressure) = _
  rw [Fintype.sum_unique]

theorem source_central [Nonempty B] {N : ℕ} (hi : Stationary.Interior A N)
    (z : ↥L.nodes → B) :
    C.source (box N) (waiting C.q C.kernel ha g 0 z) =
      C.source (box N) (central C.kernel ha g) :=
  congrArg (C.source (box N)) (funext fun x => (waiting_initial C.q C.kernel ha g hi z x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
