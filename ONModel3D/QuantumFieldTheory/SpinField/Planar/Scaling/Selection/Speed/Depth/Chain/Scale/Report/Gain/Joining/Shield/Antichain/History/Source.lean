module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Quotient

/-! Sum the actual activation packets at a fixed observed word first. A common factor in this word sum cancels only after taking the full physical pressure. -/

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

open Precision.Chart (valuation)
variable {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (G : ∀ i, B → E i)
    {α : ℝ}

def numerator (V : Finset Site) (x : Words B V) :=
  ∑ D : ↥(packets H (Board.available H V ∅)),
    C.Q V (Board.board C.scheme C.length C.η (empty_subset V) D.property
      (fun _ : Words B ∅ => Acceleration.Support.point C.η (Acceleration.Support.unit F (w₀) r ∅))
      (C.d 0) C.W x)

theorem source_eq (V : Finset Site) (f : Words B V → ℝ) :
    C.source V f = ∑ x, C.numerator V x * f x := by
  unfold source Board.read Board.part numerator
  simp only [sum_mul]
  exact sum_comm

theorem factored
    (h : ∀ x : Words B V, O (fun i => G i (x i)) = α * C.numerator V x)
    (f : Words B V → ℝ) :
    valuation O G f = α * C.source V f := by
  rw [valuation,C.source_eq,mul_sum]
  exact sum_congr rfl fun x _ => by rw [h x,mul_assoc]

theorem same_quotient
    (h : ∀ x : Words B V, O (fun i => G i (x i)) = α * C.numerator V x)
    (hp : 0 < valuation O G (fun _ => 1)) (f : Words B V → ℝ) :
    α ≠ 0 ∧ C.source V (fun _ => 1) ≠ 0 ∧
      valuation O G f / valuation O G (fun _ => 1) =
        C.source V f / C.source V (fun _ => 1) := by
  rw [C.factored O G h] at hp
  have hn := left_ne_zero_of_mul hp.ne'
  refine ⟨hn,right_ne_zero_of_mul hp.ne',?_⟩
  rw [C.factored O G h,C.factored O G h,mul_div_mul_left _ _ hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
