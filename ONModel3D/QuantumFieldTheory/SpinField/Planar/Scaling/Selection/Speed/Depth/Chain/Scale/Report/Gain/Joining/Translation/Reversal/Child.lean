module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Scale
import Mathlib.Tactic.Ring

/-! Remove the price of the empty child exactly, on either side of the retained prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (scale weight branches remainder nextMark capacity advance)
variable {α : ℂ}

theorem child_empty (hH : 0 ≤ H) (hs : ∀ X ∈ S, Connected H X) :
    child m H S D t z b ∅ ∅ = b ∅ := by
  have h := (priced_branch (m := m) (P := ∅) (M := ∅) (D := D) (t := t) (z := z)
    (b := b) (α := 1) (ω := fun _ => 1) hs (fun _ => one_ne_zero)).empty
  simpa only [scaled,Packet.scale,prod_empty,inv_one,one_mul,Packet.restore,size,sum_empty,pow_zero,
    marked_empty hH] using h

theorem refund (ω : Finset Site → ℂ) (hw : ∀ X, ω X ≠ 0)
    (α z t : ℂ) (V : Finset (Finset Site)) :
    (∏ X ∈ V, Packet.weight ω t X) * (α*(Packet.scale ω V)⁻¹*z) = α*(t^size V*z) := by
  have hn : Packet.scale ω V ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hw i
  rw [Packet.weight_prod]
  calc
    _ = (Packet.scale ω V*(Packet.scale ω V)⁻¹) * (α*(t^size V*z)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
