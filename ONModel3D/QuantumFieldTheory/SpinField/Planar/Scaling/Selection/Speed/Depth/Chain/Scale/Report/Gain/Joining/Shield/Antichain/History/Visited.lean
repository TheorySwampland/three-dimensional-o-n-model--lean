module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Move

/-! Reachable histories are generated only from the vacuum and the attached packets allowed by the physical board. -/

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

variable (z : ↥L.nodes → B) (k : ℕ)

inductive Visited : ∀ (j : ℕ) (V : Finset Site),
    Stock B F (w₀) r L (C.area j) V → Prop
  | start : Visited k ∅ (Stock.origin (C.area k) F (w₀) r C.η z)
  | step {j : ℕ} {V : Finset Site} {D : Stock B F (w₀) r L (C.area j) V}
      (h : Visited j V D) (hj : j < N) (p : Marked)
      (hat : p ∈ Draw.attached m H (C.pieces j) (parents A j V))
      (hp : p.1 ∈ packets H (Board.available H (C.area j) V)) :
      Visited (j+1) (target m (parents A j V) p) (C.move hc D hj (p := p) hp)

def history (j : ℕ) (V : Finset Site) (x y : ℝ) :=
  ∃ D : Stock B F (w₀) r L (C.area j) V,
    C.Visited hc z k j V D ∧ x = C.value ha g j D ∧ y = C.baseline ha g hc D

def quietValue :=
  C.baseline ha g hc (Stock.origin (C.area k) F (w₀) r C.η z)

theorem history_zero :
    C.history ha g hc z 0 0 ∅ (C.source (C.area 0)
      (waiting C.q C.kernel ha g 0 z) / C.pressure) (C.quietValue ha g hc z 0) :=
  ⟨_,.start,(C.initial_value ha g z).symm,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
