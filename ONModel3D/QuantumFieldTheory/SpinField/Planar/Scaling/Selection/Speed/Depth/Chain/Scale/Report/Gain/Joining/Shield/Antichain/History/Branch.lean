module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Used

/-! Store the complete tuple of previous history, selected parent option and necessary central child word. Only letters requested at this height are frozen. -/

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

def nextStock : Stock B F (w₀) r L (C.area (j+1)) (target m M p) where
  inside := s.next hp
  Label := D.Label × (Σ v : ↥(options m (C.area (j+1) \ M) p),
    Words B (Prune.place J Z (target m M p ∩ Join.required J A (j+1)) p v))
  frozen i := captureWord hs (D.frozen i.1) (pull subset_union_left i.2.2)
  prior i := Prune.resize s hp i.2.1 inter_subset_left C.scheme C.length (D.prior i.1) (C.d j) C.W C.pad
    (C.kernel j) C.base C.η J i.2.2 (C.cost j)

def branchValue (p : Marked) (i : D.Label) :=
  Prune.branch (Join.required J A (j+1)) s C.scheme C.length (D.prior i) (C.d j) (C.d (j+1)) C.W C.pad (C.kernel j) C.base
    (onward C.q C.kernel ha g hs (D.frozen i)) C.η J (C.Q (C.area (j+1))) (C.cost j)
    C.pressure p

theorem sum_nextStock (f : (C.nextStock D hs s hp).Label → ℝ) :
    ∑ i, f i =
      ∑ i : D.Label, ∑ v : ↥(options m (C.area (j+1) \ M) p),
        ∑ x : Words B (Prune.place J Z (target m M p ∩ Join.required J A (j+1)) p v),
          f (i,⟨v,x⟩) := by
  let Y := ↥(options m (C.area (j+1) \ M) p)
  let X (v : Y) := Words B (Prune.place J Z (target m M p ∩ Join.required J A (j+1)) p v)
  refine (Fintype.sum_prod_type (fun i : D.Label × Sigma X => f i)).trans ?_
  exact sum_congr rfl fun i _ => Fintype.sum_sigma (fun a : Sigma X => f (i,a))

theorem next_value :
    C.value ha g (j+1) (C.nextStock D hs s hp) = ∑ i, C.branchValue ha g D hs s p i := by
  rw [value,sum_nextStock]
  refine sum_congr rfl fun i _ => ?_
  rw [branchValue,Prune.branch,dite_eq_left hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
