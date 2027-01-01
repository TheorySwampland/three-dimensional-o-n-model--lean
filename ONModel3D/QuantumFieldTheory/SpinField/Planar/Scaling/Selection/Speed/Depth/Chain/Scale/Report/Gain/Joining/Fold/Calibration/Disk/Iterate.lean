module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Descend
import Mathlib.Tactic.Ring

/-! Iterate the inverse comparison with a volume independent cost at each retained layer. -/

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

def loss (m : ℕ) (H : ℝ) (p k : ℕ) : ℝ :=
  1 + (branchCount m H p k:ℝ) * multiplier m H k

theorem loss_one (m : ℕ) (H : ℝ) (p k : ℕ) : 1 ≤ loss m H p k :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (multiplier_nonneg ..))

theorem step_cost (hE : 0 ≤ E) (m : ℕ) (H : ℝ) (p k n : ℕ) :
    (branchCount m H p k:ℝ) * (loss m H p k ^ n * (multiplier m H k * E)) ≤
      loss m H p k ^ (n+1) * E := by
  have hh := zero_le_one.trans (loss_one m H p k)
  rw [pow_succ,mul_assoc]
  calc
    _ = loss m H p k ^ n * ((branchCount m H p k * multiplier m H k) * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hE) (pow_nonneg hh _)

set_option maxHeartbeats 2400000 in
theorem Compared.iterate (g : Geometry m H r u δ) (hi : i ≤ k)
    (h : Compared H (Packet.central m N (j+1)) E D D' z z' i d)
    (hE : 0 ≤ E) (hd : d ≤ i) (hM : Packet.inside M B) (hp : M.card + (i-d) ≤ p)
    (hU : Guard m H N k B U (j+1) n) (hU' : Guard m H N k B U' (j+1) n)
    (hc : 0 < n → Common (Packet.central m N (j+1)) D D') :
    ‖sectionSum m H U j M D z n - sectionSum m H U' j M D' z' n‖ ≤ loss m H p k ^ n * E := by
  induction n generalizing j M D D' z z' d E with
  | zero =>
    rw [pow_zero,one_mul,sectionSum,sectionSum]
    exact h.error ∅ (Packet.empty_packet ..) (by simpa [size] using hd)
      (by simp [Packet.inside,support])
  | succ n ih =>
    have h₀ := hU.2.1
    have h₁ := hU.2.2.1
    have hj : j+1 < N/2 := by omega
    have ha := shared_branches g hU hU' hM (show i-d ≤ k by omega)
    have hE₁ := mul_nonneg (multiplier_nonneg m H k) hE
    rw [h.left.reduce g,h.right.reduce g,← ha]
    apply le_trans _ (step_cost hE m H p k n)
    refine sum_error _ (mul_nonneg (pow_nonneg (zero_le_one.trans (loss_one ..)) _) hE₁)
      (active_bound g.positive.le (by omega : M.card ≤ p) (by omega : i-d ≤ k)) ?_
    intro v hv
    have hv' := (mem_filter.mp (ha ▸ hv : v ∈ active m H (labels H U' (j+1)) M (i-d))).1
    obtain ⟨hv,hs⟩ := mem_filter.mp hv
    have hs' := hs.trans (show i-d ≤ k by omega)
    have h₂ := (hU.2.2.2 _ le_rfl (by omega)).1
    have h₃ := (hU'.2.2.2 _ le_rfl (by omega)).1
    have hh := h.child g hE hi (hc (Nat.succ_pos n)) hj h₂ h₃ hv hv'
      (central_branch g hU hM hv hs')
    have hb := next_inside g hM hU.1.large hv hs'
    have hn := next_count m M (v := v) (branch hv)
    apply price_error (branch hv)
    exact ih hh hE₁ (by omega) hb (by omega) hU.tail hU'.tail
      (fun he => next_common he hU.tail hU'.tail)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
