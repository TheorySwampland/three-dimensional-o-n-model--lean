module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Restore

/-! Regroup the finite denominator and restore each removed pressure on the original physical support. -/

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

theorem total_lift (g : Geometry m H r u δ) (hi : Draw.Includes m H S P)
    (hp : ∀ Y ∈ P, Connected H Y) :
    Packet.total H S (Packet.restore t z) =
      Packet.total H P (Packet.restore t (lift m H S t z)) := by
  rw [Packet.total,Packet.total,Draw.regroup_sum g hi,← Packet.packets_eq hp]
  exact sum_congr rfl fun T hT => (restore_lift (mem_packets.mp hT).2).symm

theorem split_layer (g : Geometry m H r u δ) (h : Legal m H U N z t) (hj : j < N)
    (hp : (U (j+1)).image (Block.index 0 m) ⊆ U (j+2)) :
    partition m H U z t j = scalar m H U z t j * partition m H U z t (j+1) := by
  rw [partition,labels,removed g.positive.le (h j hj),scalar,partition,rise]
  exact congrArg (_ * ·) (total_lift g (includes hp) (fun _ => Packet.piece_connected g.positive.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
