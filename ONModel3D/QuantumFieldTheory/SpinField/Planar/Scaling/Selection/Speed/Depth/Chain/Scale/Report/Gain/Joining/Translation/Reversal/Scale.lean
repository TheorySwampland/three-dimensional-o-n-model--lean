module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Walk
import Mathlib.Tactic.Ring

/-! Keep the external branch price separate from the magnetic and scalar readings for a single normalized transfer. -/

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

def scaled (α : ℂ) (b : Reading) : Reading := fun T => α * b T

theorem scaled_value (α : ℂ) (b z : Reading) :
    Packet.value H S D z (scaled α b) = α * Packet.value H S D z b := by
  rw [Packet.value,Packet.value,Packet.total,Packet.total,Packet.total]
  simp only [scaled,← mul_sum,mul_div_assoc]

theorem scaled_ratio (hH : 0 ≤ H) (h : Regular t (gas H z) X)
    (hd : D ⊆ pieces (lattice H) X) (b : Reading) (α : ℂ) :
    Packet.value H (pieces (lattice H) X) D (Packet.restore t z) (scaled α (Packet.restore t b)) =
      Packet.value H (pieces (lattice H) X) (pieces (lattice H) X)
        (Packet.restore t (bare H t z)) (scaled α (Packet.restore t (markedAt H t z D b))) := by
  rw [scaled_value,scaled_value,ratioAt hH h hd]

def child (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (t : ℂ)
    (z b : Reading) (V : Finset (Finset Site)) : Reading :=
  Packet.pass m H S (fun _ => markedAt H t z D b) V t

theorem priced_branch {ω : Finset Site → ℂ} (hs : ∀ X ∈ S, Connected H X)
    (hw : ∀ X, ω X ≠ 0) :
    Packet.Branch m H S S P M (scaled α (Packet.restore t (markedAt H t z D b)))
      (Packet.weight ω t) (fun V => scaled (α*(Packet.scale ω V)⁻¹)
        (Packet.restore t (child m H S D t z b V))) := by
  intro V hv hp T ht
  have he := Packet.append_branch (f := markedAt H t z D b) (t := t) hs hw V hv hp T ht
  simp only [scaled,← mul_sum]
  rw [he]
  simp only [Packet.restore,Packet.append,child,Packet.pass]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
