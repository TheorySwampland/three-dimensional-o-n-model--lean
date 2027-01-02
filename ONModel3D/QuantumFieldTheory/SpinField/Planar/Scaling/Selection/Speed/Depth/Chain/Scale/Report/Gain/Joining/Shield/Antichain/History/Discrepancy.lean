module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite-volume comparison may also pay a small residual in the test and the pressure. The residual is measured against the known positive denominator. -/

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

theorem discrepancy (hp : 0 < valuation O G (fun _ => 1))
    (hf : C.source V (fun _ => 1) ≠ 0)
    (f : Words B V → ℝ) {d₀ d₁ B₀ : ℝ}
    (h : |valuation O G f - α * C.source V f| ≤ d₁)
    (h₀ : |valuation O G (fun _ => 1) - α * C.source V (fun _ => 1)| ≤ d₀)
    (hb : |C.source V f / C.source V (fun _ => 1)| ≤ B₀) :
    |valuation O G f / valuation O G (fun _ => 1) -
      C.source V f / C.source V (fun _ => 1)| ≤
        (d₁ + d₀*B₀) / valuation O G (fun _ => 1) := by
  let x := valuation O G f
  let y := valuation O G (fun _ => 1)
  let u := C.source V f
  let v := C.source V (fun _ => 1)
  have hy : y ≠ 0 := hp.ne'
  have hv : v ≠ 0 := hf
  have he : x/y - u/v = ((x-α*u) - (y-α*v) * (u/v)) / y := by
    field_simp
    ring
  change |x/y-u/v| ≤ (d₁+d₀*B₀)/y
  rw [he,abs_div,abs_of_pos (show 0 < y from hp)]
  refine div_le_div_of_nonneg_right ((abs_sub ..).trans ?_) hp.le
  rw [abs_mul]
  exact add_le_add h (mul_le_mul h₀ hb (abs_nonneg _) ((abs_nonneg _).trans h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
