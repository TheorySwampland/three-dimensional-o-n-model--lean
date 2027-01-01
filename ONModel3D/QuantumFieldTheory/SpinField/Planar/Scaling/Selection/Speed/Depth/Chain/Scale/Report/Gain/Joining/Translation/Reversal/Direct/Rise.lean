module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Conserve

/-! The full low space includes the vacuum channel. Merge the activity by the actual tensor rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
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


def rise (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) : ℕ → Reading
  | 0 => z
  | i+1 => Average.lift m H (labels H U (i+1)) t (rise m H U z t i)

def partition (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) (j : ℕ) :=
  Packet.total H (labels H U (j+1)) (Packet.restore t (rise m H U z t j))

theorem rise_empty (he : z ∅ = 1) (j : ℕ) :
    Packet.restore t (rise m H U z t j) ∅ = 1 := by
  induction j with
  | zero => simp [rise,Packet.restore,size,he]
  | succ i ih =>
    rw [Packet.restore,rise,Average.lift_empty]
    exact ih

theorem conserved (g : Geometry m H r u δ)
    (hp : (U (j+1)).image (Block.index 0 m) ⊆ U (j+2)) :
    partition m H U z t j = partition m H U z t (j+1) := by
  rw [partition,partition,rise]
  exact Average.total_lift g (Average.includes hp) (fun _ => Packet.piece_connected g.positive.le)

theorem partition_eq (g : Geometry m H r u δ)
    (hp : ∀ i < N, (U (i+1)).image (Block.index 0 m) ⊆ U (i+2)) :
    partition m H U z t 0 = partition m H U z t N := by
  induction N with
  | zero => rfl
  | succ i ih => exact (ih fun j hj => hp j (by omega)).trans (conserved g (hp i (Nat.lt_succ_self i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
