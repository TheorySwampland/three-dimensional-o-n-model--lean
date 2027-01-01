module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Marked
import Mathlib.Tactic.Ring

/-! A single quotient update uses the same bare pressure for every branch, including the empty marking. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

theorem ratio (g : Geometry m H r u δ) (hi : Draw.Includes m H S P)
    (hp : ∀ Y ∈ P, Connected H Y) (hw : ∀ X, ω X ≠ 0)
    (M : Finset Site) (α : ℂ) :
    Packet.value H S S (Packet.restore t (bare H t z))
      (scaled α (Packet.restore t (markedAt H t z D b))) =
      ∑ V ∈ branches m H S M, (Draw.price V.1:ℂ) *
        ((∏ X ∈ V.1, Packet.weight ω t X) *
          Packet.value H P (distant (lattice H) P (M ∪ Draw.output m V.2))
            (Packet.restore t (lift m H S t (bare H t z)))
            (scaled (α*(Packet.scale ω V.1)⁻¹) (Packet.restore t (child m H S D t z b V)))) := by
  rw [scaled_value,Packet.value,total_pass g hi hp _ M,total_lift g hi hp,sum_div,mul_sum]
  refine sum_congr rfl fun V _ => ?_
  rw [scaled_value,refund _ hw,Packet.value,child]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
