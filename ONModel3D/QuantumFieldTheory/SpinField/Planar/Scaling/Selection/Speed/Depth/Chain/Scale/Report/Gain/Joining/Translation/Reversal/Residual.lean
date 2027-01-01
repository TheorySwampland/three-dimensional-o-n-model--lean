module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Measured

/-! Use the original single-support values for the scalar objects and erase forbidden magnetic readings only. -/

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

def gas (H : ℝ) (z : Reading) := scalars H z

def bare (H : ℝ) (t : ℂ) (z : Reading) : Reading := normalizedPacket t H (gas H z) z

def markedAt (H : ℝ) (t : ℂ) (z : Reading) (D : Finset (Finset Site)) (b : Reading) : Reading :=
  normalizedPacket t H (gas H z) (mask D b)

theorem ratioAt (hH : 0 ≤ H) (h : Regular t (gas H z) X)
    (hd : D ⊆ pieces (lattice H) X) (b : Reading) :
    Packet.value H (pieces (lattice H) X) D (Packet.restore t z) (Packet.restore t b) =
      Packet.value H (pieces (lattice H) X) (pieces (lattice H) X)
        (Packet.restore t (bare H t z)) (Packet.restore t (markedAt H t z D b)) := by
  have eq := marked_ratio hH h hd b z
  rw [Packet.value,Packet.value,div_eq_inv_mul,div_eq_inv_mul]
  exact eq

theorem bare_empty (hH : 0 ≤ H) (z : Reading) (t : ℂ) : bare H t z ∅ = z ∅ :=
  preserves_empty hH (scalar_empty hH z) z

theorem marked_empty (hH : 0 ≤ H) (z b : Reading) (D : Finset (Finset Site)) (t : ℂ) :
    markedAt H t z D b ∅ = b ∅ := by
  rw [markedAt,gas,preserves_empty hH (scalar_empty hH z),mask,ite_eq_left (empty_subset _)]

theorem removed (hH : 0 ≤ H) (h : Regular t (gas H z) X) :
    total H (pieces (lattice H) X) (Packet.restore t z) =
      pressure t (gas H z) X * total H (pieces (lattice H) X) (Packet.restore t (bare H t z)) :=
  regroup hH h z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
