module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One

/-! When all sites are read at a single level the frozen test on the minimal observation set is the original function on its original word. -/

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
open Precision.Circuit.Exterior (Reading)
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

variable {S : Finset Site} (hS : ∀ z ∈ S, (j,z) ∈ L.nodes)
    (z : ↥L.nodes → B) (f : Words B S → ℝ)

omit [Fintype B] in
theorem captured (e : sites (single hS) j ⊆ Z)
    (e' : S ⊆ Z) (x : Words B Z) :
    testAt hS f (stops _ (single_node hS) (captureWord e z x)) = f (pull e' x) := by
  refine congrArg f (funext fun y => ?_)
  let p : ↥(single hS) := ⟨stamp hS y,stamp_mem hS y⟩
  let k : ↥L.nodes := ⟨(j,y.val),hS _ y.property⟩
  have he : (single_node hS p.val p.property).choose = k :=
    Sum.inr.inj (single_node hS p.val p.property).choose_spec.symm
  have hs : y.val ∈ sites (single hS) j := by rw [sites_single]; exact y.property
  change captureWord e z x (single_node hS p.val p.property).choose = _
  rw [he,captureWord,freeze,ite_eq_left (show Sum.inr k ∈ single hS from stamp_mem hS y),
    overwrite,dite_eq_left (show k.val.1 = j ∧ k.val.2 ∈ _ from ⟨rfl,hs⟩)]
  rfl

def observed (j : ℕ) (f : Words B S → ℝ) :=
  Board.part C.scheme C.length C.η (empty_subset S) (Board.start B F (w₀) r C.η) (C.d j)
    C.W (C.Q S) f (empty_packet H _)

theorem observed_eq (e : sites (single hS) j ⊆ Z) (he : Z = S) :
    Board.part C.scheme C.length C.η (empty_subset Z) (Board.start B F (w₀) r C.η)
      (C.d j) C.W (C.Q Z)
      (fun x => testAt hS f (stops _ (single_node hS) (captureWord e z x)))
      (empty_packet H _) = C.observed j f := by
  subst Z
  rw [funext (captured hS z f e (Subset.refl _))]
  rfl

omit [Fintype B] in
theorem origin_sum (U : Finset Site) (F : Frame κ) (v r : ℝ) (η : Wide)
    (z : ↥L.nodes → B) (h : (Stock.origin U F v r η z).Label → ℝ) :
    ∑ i, h i = h () :=
  Fintype.sum_unique (fun i : Unit => h i)

theorem first_capture :
    C.capture (single_node hS) (testAt hS f) (Stock.origin (C.area j) F (w₀) r C.η z) =
      C.observed j f := by
  rw [capture,origin_sum]
  exact C.observed_eq hS z f subset_union_right (by rw [empty_union,sites_single])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
