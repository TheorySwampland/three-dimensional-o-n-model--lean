module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Compare

/-! Use the same marking choices and keep the original common coefficient table in each descendant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

variable {E : ℝ} {d : ℕ}

def multiplier (m : ℕ) (H : ℝ) (k : ℕ) : ℝ := ↑(choiceCount m H k ^ k)

theorem multiplier_nonneg (m : ℕ) (H : ℝ) (k : ℕ) : 0 ≤ multiplier m H k :=
  Nat.cast_nonneg _

set_option maxHeartbeats 1800000 in
theorem Compared.child (h : Compared H (Packet.central m N j) E D D' z z' i d)
    (g : Geometry m H r u δ) (hE : 0 ≤ E) (hi : i ≤ k)
    (hc : Common (Packet.central m N j) D D') (hj : j < N/2)
    (hu : Packet.contains (U j) (Packet.central m N j)) (hu' : Packet.contains (U' j) (Packet.central m N j))
    (hv : v ∈ branches m H (labels H U j) M)
    (hv' : v ∈ branches m H (labels H U' j) M)
    (hs : Packet.inside (support v.1) (Packet.central m N j)) :
    Compared H (Packet.central m N (j+1)) (multiplier m H k * E)
      (remainder m H U j M v) (remainder m H U' j M v)
      (childSum m H (labels H U j) D z v)
      (childSum m H (labels H U' j) D' z' v) i (d+size v.1) := by
  refine ⟨h.left.child g hv,h.right.child g hv',?_⟩
  intro T ht hi' ht'
  have hp := (mem_packets.mp ht).2
  rw [child_eq g hj hu' hu ht',childSum,childSum]
  apply sum_error _ hE
  · rw [card_univ]
    exact count hp (by omega) g.positive.le
  intro w _
  have ha := allowed hp
  rw [Draw.cost_eq w g ha]
  apply price_error ((Draw.components w ha).packet g)
  exact h.masked hE hc (assembled g (branch hv) ht w)
    (central_union hs (central_assembly g hj ht' w))

theorem shared_branches (g : Geometry m H r u δ)
    (h : Guard m H N k B U j (n+1)) (h' : Guard m H N k B U' j (n+1))
    (hM : Packet.inside M B) (hi : i ≤ k) :
    active m H (labels H U j) M i = active m H (labels H U' j) M i := by
  have hh := h.2.2.2 j le_rfl (by omega)
  have hh' := h'.2.2.2 j le_rfl (by omega)
  exact Subset.antisymm
    (active_subset g.positive.le hM hi fun x hx => hh'.1 x (hx.trans hh'.2))
    (active_subset g.positive.le hM hi fun x hx => hh.1 x (hx.trans hh.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
