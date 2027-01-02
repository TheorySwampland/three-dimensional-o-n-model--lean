module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Term.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One

/-! A retained term keeps a finite joint test over all unmodified letters. It is one signed graph per joint assignment. Only the already exposed inputs enter its cost. -/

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

open Acceleration.Register (size)
open Arrival (active amount amount_nonneg)
open Prune (expense expense_nonneg)

structure Term (B : Type) (F : Frame κ) (v r : ℝ) (L : Experiment.Layout m) (V : Finset Site) where
  Label : Type
  [finite : Fintype Label]
  frozen : Label → ↥L.nodes → B
  graph : Label → Space F v r V
  cost : ℝ
  nonneg : 0 ≤ cost

attribute [instance] Term.finite

def Term.initial (F : Frame κ) (v r : ℝ) (η : Wide) (z : ↥L.nodes → B) :
    Term B F v r L ∅ where
  Label := Unit
  frozen _ := z
  graph _ := Acceleration.Support.point η (Acceleration.Support.unit F v r ∅)
  cost := 1
  nonneg := zero_le_one

variable (D : Term B F v r L V) (t : Words B V → ℝ)

def Term.read (i : D.Label) (z : Words B V) := t z • D.graph i

def Term.test (ψ : (↥L.nodes → B) → (Words B V → Space F v r V) → ℝ) :=
  ∑ i : D.Label, ψ (D.frozen i) (D.read t i)

def factor (t : Words B V → ℝ) := ∑ z, |t z|

theorem factor_nonneg : 0 ≤ factor t := sum_nonneg fun _ _ => abs_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
