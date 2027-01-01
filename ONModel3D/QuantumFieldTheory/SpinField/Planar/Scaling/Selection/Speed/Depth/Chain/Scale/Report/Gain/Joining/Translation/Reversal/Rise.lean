module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Residual

/-! Only the final scalar needs to be close to one. Every earlier pressure is retained exactly. -/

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

def rise (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) : ℕ → Reading
  | 0 => z
  | i+1 => Packet.collapse m H (labels H U (i+1)) t (bare H t (rise m H U z t i))

def scalar (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) (j : ℕ) :=
  pressure t (gas H (rise m H U z t j)) (U (j+1))

def partition (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) (j : ℕ) :=
  total H (labels H U (j+1)) (Packet.restore t (rise m H U z t j))

def Legal (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (z : Reading) (t : ℂ) :=
  ∀ j < N, Regular t (gas H (rise m H U z t j)) (U (j+1))

theorem rise_transfer (hH : 0 ≤ H) (j : ℕ) :
    Packet.Transfer m H (labels H U (j+1)) (labels H U (j+2))
      (Packet.restore t (bare H t (rise m H U z t j))) (Packet.restore t (rise m H U z t (j+1))) := by
  rw [rise]
  exact Packet.collapse_transfer (fun _ => Packet.piece_connected hH)

theorem rise_empty (hH : 0 ≤ H) (he : z ∅ = 1) (j : ℕ) :
    Packet.restore t (rise m H U z t j) ∅ = 1 := by
  induction j with
  | zero => simp [rise,Packet.restore,size,he]
  | succ i ih =>
    rw [(rise_transfer (m := m) (z := z) (t := t) (U := U) hH i).empty,Packet.restore,bare_empty hH]
    exact ih

theorem split_layer (g : Geometry m H r u δ) (h : Legal m H U N z t) (hj : j < N)
    (hp : (U (j+1)).image (Block.index 0 m) ⊆ U (j+2)) :
    partition m H U z t j = scalar m H U z t j * partition m H U z t (j+1) := by
  rw [partition,labels,removed g.positive.le (h j hj),scalar,partition]
  exact congrArg (_ * ·) ((rise_transfer g.positive.le j).total_eq g
    (Packet.first_includes m H hp) (fun _ => Packet.piece_connected g.positive.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
