module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Occurrence

/-! A single set of new stops has a finite initial mass before the long empty continuation. This cost is independent of the duration of that continuation. -/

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

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

variable (z : ↥L.nodes → B)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Precision.Circuit.Roster (coreSites)
open Shield.Terminal
local notation "J" => zone m C.width
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)
variable {R k : ℕ} (hm : 0 < m) (hb : 2 ≤ W) (hη : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1)

variable {S : Finset Site} (e : ∀ z ∈ S, (j,z) ∈ L.nodes)
    (ht : C.Covered (single e) N)

def initialMass (k : ℕ) :=
  Decay.factor F C.η m k * Board.startSize F B (w₀) r C.η * C.slotPrice ^ k

theorem origin_mass (R₀ : Finset Site) (F : Frame κ) (v r : ℝ) (η : Wide) (z : ↥L.nodes → B) :
    mass (Stock.origin R₀ F v r η z) = Board.startSize F B v r η := by
  change ∑ i : Unit, Board.startSize F B v r η = _
  rw [Fintype.sum_unique]

theorem initial_mass :
    mass (C.move ht (Stock.origin (C.area j) F (w₀) r C.η z) hj
      (p := Draw.empty) (empty_packet ..)) ≤ C.initialMass S.card := by
  have hg := C.quiet_mass ht (Stock.origin (C.area j) F (w₀) r C.η z) hj (single_height e)
  rw [sites_single,empty_union,sdiff_empty] at hg
  rw [origin_mass] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
