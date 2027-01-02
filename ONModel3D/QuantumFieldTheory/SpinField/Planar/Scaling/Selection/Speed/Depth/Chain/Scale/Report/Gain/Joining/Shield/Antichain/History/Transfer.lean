module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Read

/-! Reduce the stopped probability estimate to a terminal bound on reachable histories. Both the observed and empty values are evaluations of the same course. -/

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

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
    (hw : ∀ j < N, ∀ X, 0 < C.cost j X)

theorem visited_next (hv : C.Visited hc z k j V D)
    (hat : p ∈ Draw.attached m H (C.pieces j) (parents A j V))
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V)) :
    C.history ha g hc z k (j+1) (target m (parents A j V) p)
      (C.nextRead ha g hc D hj p) (C.nextBase ha g hc D hj p) := by
  rw [nextRead,nextBase,dite_eq_left hp,dite_eq_left hp]
  exact ⟨_,hv.step hj p hat hp,rfl,rfl⟩

include hu hw in
theorem carried
    (hb : ∀ V D, C.Visited hc z k N V D → |C.value ha g N D| ≤ B₀) :
    Carried A H C.pieces C.cost N B₀ (C.history ha g hc z k) where
  finish _ _ _ := by
    rintro ⟨D,hv,rfl,rfl⟩
    exact ⟨hb _ D hv,C.baseline_end ha g hc D⟩
  split j hj V _ _ := by
    rintro ⟨D,hv,rfl,rfl⟩
    right
    refine ⟨Board.available H (C.area j) V,C.nextRead ha g hc D hj,C.nextBase ha g hc D hj,
      C.empty_base ha g hc D hj,C.payment ha g hc D hj h b hu hw,?_⟩
    intro p hat hp
    exact C.visited_next ha g hc D hj z k hv hat hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
