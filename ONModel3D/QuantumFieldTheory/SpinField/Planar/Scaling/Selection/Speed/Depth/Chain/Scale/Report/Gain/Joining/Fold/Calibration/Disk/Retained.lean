module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Pair
import Mathlib.Tactic.Linarith

/-! Bound the complete retained coefficient using the fixed number of microscopic starts. -/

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


variable {A : Type} [MeasurableSpace A] {Z Z' : Tilt A}
    {F G : Finset Site → ℂ} {L : ℂ → Finset Site → ℂ}
    {hH : 0 ≤ H}

open Attach (starts)
open Normalize (Restores)



set_option maxHeartbeats 2400000 in
theorem retained_error (g : Geometry m H r u δ) (hi : i ≤ k) (hE : 0 ≤ E)
    (he : Close (Packet.central m N 1) E F G i)
    (hs : ∀ X ⊆ Z.zone, i < X.card → F X = 0)
    (hs' : ∀ X ⊆ Z'.zone, i < X.card → G X = 0)
    (hM : Packet.inside M B) (hp : M.card ≤ p)
    (hb : (k+1:ℝ)*H ≤ B) (h₀ : 2*B ≤ Packet.central m N 1)
    (hu : U 1 = Z.zone) (hu' : U' 1 = Z'.zone)
    (hU : Guard m H N k B U 1 (ℓ/4)) (hU' : Guard m H N k B U' 1 (ℓ/4))
    (hz : Packet.contains Z.zone (2*B)) (hz' : Packet.contains Z'.zone (2*B))
    {K : ℕ} (hK : Packet.Count H p k K) :
    ‖retain m H g.positive.le U ℓ Z M F - retain m H g.positive.le U' ℓ Z' M G‖ ≤
      K * (loss m H (p+k) k ^ (ℓ/4) * E) := by
  have ha : initial Z.zone g.positive.le m M i = initial Z'.zone g.positive.le m M i :=
    Subset.antisymm (initial_subset hM hb hi hz') (initial_subset hM hb hi hz)
  rw [first_sum g U ℓ M hs,first_sum g U' ℓ M hs',← ha]
  refine sum_error _ (mul_nonneg (pow_nonneg (zero_le_one.trans (loss_one ..)) _) hE)
    (hK.seed g.positive.le Z.zone hp m i hi) ?_
  intro W hW
  exact first_error g hi hE he hs hs' hM hp hb h₀ hu hu' hU hU' hW (ha ▸ hW)

theorem twice (g : Geometry m H r u δ) (hb : 0 ≤ B) (k : ℕ) :
    2*B ≤ (width m:ℝ)*B + Packet.radius m H k :=
  (mul_le_mul_of_nonneg_right (by linarith only [g.broad] : 2 ≤ (width m:ℝ)) hb).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
