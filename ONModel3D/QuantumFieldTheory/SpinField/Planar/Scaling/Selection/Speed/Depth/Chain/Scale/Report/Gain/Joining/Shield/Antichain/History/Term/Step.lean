module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Unchanged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Division

/-! Separate the actual vacant letters at one reachable step. Free positions belong to the current stopped set and are disjoint from the next required child stencil. -/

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

open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (coreSites pull)
open Precision.Circuit.Transmit (Scope target)
open Precision.Circuit.Board (available vacant)
open Precision.Raise (Touched)
open Translation.Packet (mem_packets)
open Turn
open Real (exp)
variable [Fintype B] {C : Course F B m a u r H δ} {p : Marked}
local notation "v₀" => r*(1/2+δ)
local notation "J" => zone m C.width
local notation "U₀" => Join.held A j V
local notation "M₀" => parents A j V
local notation "P₀" => target m (parents A j V) p
local notation "I₀" => Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)
local notation "R₀" => options m (C.area (j+1) \ parents A j V) p

structure Step (C : Course F B m a u r H δ) (A : Finset L.Index) (N j : ℕ)
    (V : Finset Site) (p : Marked) : Prop where
  time : j < N
  scope : Scope m (C.area j) (C.area (j+1)) V (V ∪ sites A j) (parents A j V)
  attach : p ∈ Draw.attached m H (C.pieces j) (parents A j V)
  compatible : p.1 ∈ packets H (Board.available H (C.area j) V)
  regular : ∀ i y, L.Regular i y
  apart : (A : Set L.Index).Pairwise fun x y => Disjoint (below L x) (below L y)

namespace Step

variable (s : Step C A N j V p)
    (e : ↥(options m (C.area (j+1) \ parents A j V) p))

include s in
theorem divide :
    Prune.Division (vacant (Prune.place J (U₀) I₀ p e) V e.val)
      (Join.ordinary J I₀ V e.val) (Join.free (sites A j) V e.val) :=
  ⟨Join.split_vacant (X:=C.area (j+1)) (M:=M₀) (p:=p) e A j V I₀ J,
    Join.separated (U:=V) (v:=e.val) (I:=I₀) («J»:=J) (j:=j)
      s.regular s.apart (show I₀ ⊆ Join.required J A (j+1) from inter_subset_right)⟩

include s in
theorem remote :
    Disjoint (coreSites J I₀) (Join.free (sites A j) V e.val) :=
  Disjoint.mono_right sdiff_subset
    (Join.stops_separate (I:=I₀) («J»:=J) (j:=j) s.regular s.apart inter_subset_right).symm

theorem parent_subset (s : Step C A N j V p) : I₀ ⊆ C.area (j+1) :=
  inter_subset_left.trans (s.scope.next s.compatible)

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
