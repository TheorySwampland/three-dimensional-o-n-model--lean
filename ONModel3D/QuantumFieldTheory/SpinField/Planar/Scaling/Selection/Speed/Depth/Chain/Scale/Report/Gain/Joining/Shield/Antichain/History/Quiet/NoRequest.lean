module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Required
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Rate

/-! After the last live level, no parent coordinate needs to be retained as a child input. Pruning thus stops adding ordinary letters to a quiet history. -/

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



open Precision.Circuit.Roster (coreSites)

theorem no_interest (e : ∀ i ∈ live A, i.val.1 < j) :
    Join.interest A j = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hx',hv⟩ := Join.mem_interest.mp hx
  exact (lt_irrefl j) (e ⟨_,hx'⟩ hv)

theorem no_sites (e : ∀ i ∈ live A, i.val.1 < j) : sites A j = ∅ :=
  Subset.antisymm (Join.stops_inside.trans (no_interest e).subset) (empty_subset _)

theorem no_request (J : Finset (Grid m)) (e : ∀ i ∈ live A, i.val.1 < j) :
    Join.required J A j = ∅ := by
  have h₀ : Join.interest A (j+1) = ∅ :=
    no_interest fun i hi => Nat.lt_succ_of_lt (e i hi)
  simp [Join.required,no_sites e,h₀,coreSites]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
