module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Transfer

/-! Start the actual packet evolution from an arbitrary retained diagram. Carry its two scalar readings with precisely the same first transition and continuation. -/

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

variable (z : ↥L.nodes → B) {k : ℕ}
    (D₀ : Stock B F (r*(1/2+δ)) r L (C.area k) Y)

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
    (hw : ∀ j < N, ∀ X, 0 < C.cost j X)

inductive Arrived : ∀ (j : ℕ) (V : Finset Site),
    Stock B F (w₀) r L (C.area j) V → Prop
  | start : Arrived k Y D₀
  | step {j : ℕ} {V : Finset Site} {D : Stock B F (w₀) r L (C.area j) V}
      (h : Arrived j V D) (hj : j < N) (p : Marked)
      (hat : p ∈ Draw.attached m H (C.pieces j) (parents A j V))
      (hp : p.1 ∈ packets H (Board.available H (C.area j) V)) :
      Arrived (j+1) (target m (parents A j V) p) (C.move hc D hj (p := p) hp)

def arrivedHistory (j : ℕ) (V : Finset Site) (x y : ℝ) :=
  ∃ D : Stock B F (w₀) r L (C.area j) V,
    C.Arrived hc D₀ j V D ∧ x = C.value ha g j D ∧ y = C.baseline ha g hc D


theorem from_origin (h : C.Visited hc z k j V D) :
    C.Arrived hc (Stock.origin (C.area k) F (w₀) r C.η z) j V D := by
  induction h with
  | start => exact .start
  | step _ hj p hat hp ih => exact ih.step hj p hat hp

theorem arrived_next (hv : C.Arrived hc D₀ j V D)
    (hat : p ∈ Draw.attached m H (C.pieces j) (parents A j V))
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V)) :
    C.arrivedHistory ha g hc D₀ (j+1) (target m (parents A j V) p)
      (C.nextRead ha g hc D hj p) (C.nextBase ha g hc D hj p) := by
  rw [nextRead,nextBase,dite_eq_left hp,dite_eq_left hp]
  exact ⟨_,hv.step hj p hat hp,rfl,rfl⟩

include hu hw in
theorem arrived_carried
    (hb : ∀ V D, C.Arrived hc D₀ N V D → |C.value ha g N D| ≤ B₀) :
    Carried A H C.pieces C.cost N B₀ (C.arrivedHistory ha g hc D₀) where
  finish _ _ _ := by
    rintro ⟨D,hv,rfl,rfl⟩
    exact ⟨hb _ D hv,C.baseline_end ha g hc D⟩
  split j hj V _ _ := by
    rintro ⟨D,hv,rfl,rfl⟩
    right
    refine ⟨Board.available H (C.area j) V,C.nextRead ha g hc D hj,C.nextBase ha g hc D hj,
      C.empty_base ha g hc D hj,C.payment ha g hc D hj h b hu hw,?_⟩
    intro p hat hp
    exact C.arrived_next ha g hc D hj D₀ hv hat hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
