module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Remainder

/-! After the last stop, the test sees only the frozen word. Keep the terminal empty packet separately from all genuine arrivals. -/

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

open Precision (Activity)
open Precision.Circuit.Board (available terminalRate)
open Precision.Fast (On)
variable (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)

def mass (D : Stock B F v r L U V) :=
  ∑ i : D.Label, Activity.size (D.prior i)

def leading :=
  ∑ i : D.Label, Board.part C.scheme C.length C.η D.inside (D.prior i) (C.d j) C.W
    (C.Q (C.area j)) (fun _ => g (stops A ha (D.frozen i)))
    (empty_packet H (Board.available H (C.area j) V))

theorem mass_nonneg (D : Stock B F v r L U V) : 0 ≤ mass D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem done_waiting (he : ∀ x ∈ live A, x.val.1 < j) (z : ↥L.nodes → B)
    (x : Words B V) :
    waiting C.q C.kernel ha g j z x = g (stops A ha z) := by
  rw [waiting,later_end C.q C.kernel ha g j (fun _ hv => (he _ hv).le)]
  refine congrArg g (funext fun i => ?_)
  let b := (ha i.val i.property).choose
  have hb : Sum.inr b ∈ A := (ha i.val i.property).choose_spec ▸ i.property
  change overwrite j z x b = z b
  exact dite_eq_right fun h => (he b (first_live hb)).ne h.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
