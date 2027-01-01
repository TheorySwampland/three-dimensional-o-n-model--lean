module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Price

/-! Charge only histories selected by the actual marked transfer. The terminal condition is applied to the original observation read at the last layer. -/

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

variable {cost : Finset Site → ℝ}

def Final (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (w : ℕ → Finset Site → ℂ) (cost : Finset Site → ℝ) (B : ℝ)
    (j : ℕ) (M : Finset Site) (D : Finset (Finset Site)) (b : Reading) (α : ℂ) : ℕ → Prop
  | 0 => ∀ T ∈ packets H D, ‖α * Packet.restore t b T‖ ≤ B/4 * ∏ X ∈ T, cost X
  | n+1 => ∀ V ∈ branches m H (labels H U (j+1)) (labels H U (j+1)) M,
      Final m H U t z w cost B (j+1) (nextMark m M V)
        (remainder m H U (j+1) M V) (descend m H U t z j D b V)
        (α*(Packet.scale (w (j+1)) V)⁻¹) n

def actual (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (j : ℕ) (D : Finset (Finset Site)) (b : Reading) (α : ℂ) :=
  Packet.value H (labels H U (j+1)) D (Packet.restore t (rise m H U z t j))
    (scaled α (Packet.restore t b))

theorem Final.done (hH : 0 ≤ H) (he : End m H U N z t cost c)
    (hc : 0 ≤ c) (hl : ℓ ≤ N) (hz : z ∅ = 1)
    (hd : D ⊆ labels H U (N+1)) (hf : Final m H U t z w cost B N M D b α 0) :
    Attach.Layers ℓ (N+1) (capacity H) B c v (N+1) R (actual m H U t z N D b α)
      (α * short m H U t z N M D b (ℓ/4-N)) := by
  have hh : ℓ/4 ≤ N := (Nat.div_le_self ..).trans hl
  have ht : α * b ∅ = scaled α (Packet.restore t b) ∅ := by simp [scaled,Packet.restore,size]
  rw [Nat.sub_eq_zero_of_le hh,short,ht,actual]
  exact Packet.finish hc he.nonneg hd (he.small_at hc hl) (rise_empty hH hz N)
    he.bound (by rw [Final] at hf; exact hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
