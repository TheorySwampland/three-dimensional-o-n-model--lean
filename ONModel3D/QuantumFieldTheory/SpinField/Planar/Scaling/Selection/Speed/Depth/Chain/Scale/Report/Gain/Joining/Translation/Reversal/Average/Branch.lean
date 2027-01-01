module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Child

/-! Averaging changes only the branch weights and the projection to the next support. -/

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

def Final (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (w : ℕ → Finset Site → ℂ) (cost : Finset Site → ℝ) (B : ℝ)
    (j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading) (α : ℂ) : ℕ → Prop
  | 0 => ∀ T ∈ packets H D, ‖α * Packet.restore t b T‖ ≤ B/4 * ∏ X ∈ T, cost X
  | n+1 => ∀ V ∈ branches m H (labels H U (j+1)) M,
      Final m H U t z w cost B (j+1) (nextMark m M V)
        (remainder m H U (j+1) M V) (descend m H U t z j D b V)
        (α*(Packet.scale (w (j+1)) V.1)⁻¹) n

def actual (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (j : ℕ) (D : Finset (Finset Site)) (b : Reading) (α : ℂ) :=
  Packet.value H (labels H U (j+1)) D (Packet.restore t (rise m H U z t j))
    (scaled α (Packet.restore t b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
