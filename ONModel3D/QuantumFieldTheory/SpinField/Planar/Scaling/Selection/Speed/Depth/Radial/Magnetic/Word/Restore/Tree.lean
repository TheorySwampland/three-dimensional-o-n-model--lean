module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Buffer

/-! The reported variable at every depth uses the same final set. Each step is the backward action of the actual channel on a complete pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Trace (Buffered Fixed pack Packed cells_pack)
open Joining.Passage.Prediction (route charge)
open Carrier.Tier (Route)
open Meet.Taylor (table)

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

def tree (hc : Meet.Mixing.Interior K) (hw : W ⊆ V) :
    ∀ n : ℕ, Report (LettersOn A (canvas m V n)) (LettersOn A W)
  | 0 => direct A hw
  | n+1 => unpacked m (prior (Meet.Terminal.rule hc 0) (tree hc hw n))

theorem tree_contracts (hc : Meet.Mixing.Interior K) (hw : W ⊆ V) (n : ℕ) :
    Contracts (tree hc hw n) := by
  induction n with
  | zero => exact fun _ hh _ => hh _
  | succ n ih =>
    intro h hh x
    exact ih.prior (Meet.Terminal.rule hc 0) h hh (pack m _ x)

def expense (m b h : ℕ) (V : Finset Site) (c D : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, 3 * charge b (canvas m V i) c D ((i+1)*h)

def envelope (H N : ℕ) (u : Site) := window (N+H) u

theorem rim_subset (H N : ℕ) (u : Site) : Survey.ring u H ⊆ envelope H N u := by
  intro x hx
  refine window_le _ (Nat.le_add_left H N) ?_
  rw [window_iff,← sub_eq_neg_add]
  exact ((Survey.ring_mem ..).mp hx).1

theorem depth_fee {h b : ℕ} (n : ℕ) : b*((n+1)*h) ≤ (n+1)*((b+1)*h) := by
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
