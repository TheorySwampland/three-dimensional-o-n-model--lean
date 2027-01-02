module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terminal

/-! A finite history stores the earlier stopped letters and a signed graph for each remaining assignment on the retained sites. Its original pressure is kept unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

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

structure Stock (B : Type) (F : Frame κ) (v r : ℝ) (L : Experiment.Layout m)
    (U V : Finset Site) where
  inside : V ⊆ U
  Label : Type
  [finite : Fintype Label]
  frozen : Label → ↥L.nodes → B
  prior : Label → Words B V → Space F v r V

attribute [instance] Stock.finite

def Stock.origin (U : Finset Site) (F : Frame κ) (v r : ℝ) (η : Wide)
    (z : ↥L.nodes → B) : Stock B F v r L U ∅ where
  inside := empty_subset _
  Label := Unit
  frozen _ := z
  prior _ _ := Acceleration.Support.point η (Acceleration.Support.unit F v r ∅)

structure Course (F : Frame κ) (B : Type) [Fintype B] (m a : ℕ)
    (u r H δ : ℝ) where
  scheme : Scheme F u r H δ m a
  length : Length F u r δ
  η : Wide
  area : ℕ → Finset Site
  W : B → Slot.Mass F u
  d : ℕ → Entries B F (r*(1/2+δ)) r
  Q : ∀ X, Space F (r*(1/2+δ)) r X →L[ℝ] ℝ
  pad : B
  kernel : Rules B m
  base : Word B m → Law B
  q : Law B
  width : ℝ
  cost : ℕ → Finset Site → ℝ
  pressure : ℝ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
