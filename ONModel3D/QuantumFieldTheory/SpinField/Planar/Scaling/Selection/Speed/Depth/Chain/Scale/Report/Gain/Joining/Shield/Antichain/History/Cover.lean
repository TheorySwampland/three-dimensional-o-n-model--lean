module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Gate

/-! The registration after a stop uses the parent image of both the old and newly stopped sites. Every level of a complete rectangular trial gives precisely this scope. -/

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

structure Covered (A : Finset L.Index) (N : ℕ) : Prop where
  full : ∀ j < N, ∀ x, x ∈ C.area j ↔ index 0 m x ∈ C.area (j+1)
  positions : ∀ j ≤ N, CoversLayer A j (C.area j)
  regular : ∀ j < N, ∀ y, L.Regular (j+1) y
  finish : ∀ z ∈ live A, z.val.1 ≤ N

def parents (A : Finset L.Index) (j : ℕ) (V : Finset Site) :=
  (V ∪ sites A j).image (index 0 m)

variable {C}

theorem Covered.scope (h : C.Covered A N)
    (D : Stock B F (w₀) r L (C.area j) V) (hj : j < N) :
    Scope m (C.area j) (C.area (j+1)) V (V ∪ sites A j) (parents A j V) :=
  ⟨h.full j hj,subset_union_left,union_subset D.inside (h.positions j hj.le).stops,rfl⟩

open Translation (Tilt)
variable [MeasurableSpace B] {R n k : ℕ} {T : Tilt (Word B m)}
    {S : Finset (charts T R n).Index}

theorem covered_boxes (hn : n ≤ N) (ht : T.zone = box R) (hr : R = Experiment.reach m N k)
    (he : ∀ j, C.area j = boxes m N k j) :
    C.Covered S N := by
  refine ⟨fun j hj x => ?_,fun j hj => ?_,fun _ _ => Experiment.Layout.regular_forest _,
    fun x hx => (levels_bound S x hx).trans hn⟩
  · rw [he,he,child_mem_iff hj]
  rw [he]
  exact levels_in ht hr hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
