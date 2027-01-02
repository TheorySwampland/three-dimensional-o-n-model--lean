module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Cover

/-! Move a history through its chosen attached mark. Keeping the empty choice at every later step still evaluates the physical history on the complete top box. -/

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

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

def move :
    Stock B F (w₀) r L (C.area (j+1)) (target m (parents A j V) p) :=
  C.nextStock D subset_union_right (hc.scope D hj) hp

def quiet : ∀ (_ : ℕ) {j : ℕ} {V : Finset Site},
    Stock B F (w₀) r L (C.area j) V → ℝ
  | 0, j, _, D => C.value ha g j D
  | n+1, j, _, D =>
      if hj : j < N then quiet n (C.move hc D hj (p := Draw.empty) (empty_packet ..))
      else C.value ha g j D

def baseline := C.quiet ha g hc (N-j) D

theorem baseline_end (D : Stock B F (w₀) r L (C.area N) V) :
    C.baseline ha g hc D = C.value ha g N D := by
  rw [baseline,Nat.sub_self,quiet]

theorem baseline_step :
    C.baseline ha g hc D =
      C.baseline ha g hc (C.move hc D hj (p := Draw.empty) (empty_packet ..)) := by
  rw [baseline,baseline,show N-j = (N-(j+1))+1 by omega,quiet,dite_eq_left hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
