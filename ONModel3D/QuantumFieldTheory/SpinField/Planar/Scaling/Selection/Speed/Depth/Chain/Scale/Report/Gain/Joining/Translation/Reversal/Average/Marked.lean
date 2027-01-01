module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Conserve

/-! Retain the normalized physical nearest packet and sum over the independent markings in the far field. -/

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

theorem total_pass (g : Geometry m H r u δ) (hi : Draw.Includes m H S P)
    (hp : ∀ Y ∈ P, Connected H Y) (b : Reading) (M : Finset Site) :
    Packet.total H S (Packet.restore t b) =
      ∑ V ∈ branches m H S M, (Draw.price V.1:ℂ) * (t^size V.1 *
        Packet.total H (distant (lattice H) P (M ∪ Draw.output m V.2))
          (Packet.restore t (pass m H S t b V))) := by
  have he : Draw.Available m H S S M := fun _ h _ _ => h
  rw [Packet.total,Draw.marked g hi Subset.rfl he,branches,Draw.eligible,sum_filter]
  refine sum_congr rfl fun V hv => ?_
  split
  · rename_i hv'
    have hd : ∀ X ∈ distant (lattice H) P (M ∪ Draw.output m V.2), Connected H X :=
      fun _ hx => hp _ (mem_filter.mp hx).1
    rw [Complex.real_smul,← Packet.packets_eq hd,Packet.total]
    apply congrArg ((Draw.price V.1:ℂ) * ·)
    rw [mul_sum]
    exact sum_congr rfl fun T ht =>
      (restore_pass g (mem_packets.mp hv').2 ht).symm
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
