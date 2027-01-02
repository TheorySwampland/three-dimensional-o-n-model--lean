module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Mean

/-! Use the measured ordinary frequencies on the same letter range as the field. This identifies every one-level leading reading with the stationary expectation. -/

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

open Reference
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)

variable [MeasurableSpace B] [MeasurableSingletonClass B]
    {θ : Wide} {Y₀ : B → Slot.Mass F u} {o o' : F.Tables} {x : Table.Map F.Tone}
    {ν : Letters B} (hp : 0 < u) (hw : C.η.val ≤ θ.val)
    (hW : C.W = reprice (F := F) (le_refl u) hw ∘ Y₀)
    (hs : Flow.value F.cost F.period_pos o C.η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width x) θ.width)
    (ht : ∀ t : Letter.Pattern B, Letter.Period.Magnetic.Cylinder.read C.scheme.protect
      C.scheme.small θ o' x (Letter.Period.Magnetic.Cylinder.alphabet C.scheme.protect hp
        C.scheme.small θ Y₀ t) = Letter.frequency ν t)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o C.η.width))
    (he : Reading C.η o Placement.empty (C.Q S))
    (hq : ∀ S y, 0 < entries ν S y)

include hs ht hi he hW in
theorem observed_mean (j : ℕ) :
    C.observed j f = (Meet.Taylor.table ν hq S).mean f := by
  rw [observed,hW]
  exact Board.ordinary_mean C.scheme C.length hp hw hs ht hi (C.d j) (C.Q S) he hq f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
