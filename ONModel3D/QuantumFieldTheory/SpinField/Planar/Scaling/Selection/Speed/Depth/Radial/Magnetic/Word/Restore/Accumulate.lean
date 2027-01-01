module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Tree

/-! Sum the actual one-layer charges from the terminal annulus down to any requested fine level. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {r : Route A (Word A m)} {u : Site} {h N : ℕ} {a B : ℝ}

set_option maxHeartbeats 900000 in
theorem accumulate (hc : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : Strict p) (ha : Fixed m r κ c D p) (hb : Joining.Passage.Annular p a B)
    (hD : 0 ≤ D) (hm : 1 ≤ m) (hh : 16 ≤ h) (hH : 16*((r.length+1)*h) ≤ H)
    (hN : H ≤ N) (n : ℕ) :
    let k := (r.length+1)*h
    let V := envelope H N u
    Forecast (table p hp (canvas m V n)) (tree hc (rim_subset H N u) n)
      (expanded m k n (H/4) u) (remote m k n H N u)
      (B * Real.exp (-(a*H)) + expense m r.length h V c D n) := by
  intro k V
  have hk : 1 ≤ k := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have ht : 16*k ≤ H := hH
  induction n with
  | zero =>
    have hi : expanded m k 0 (H/4) u ⊆ window H u := by
      simp only [expanded,wider,hub,pow_zero,one_nsmul,one_mul,pad,Nat.zero_add]
      exact window_le _ (by omega)
    have ho : remote m k 0 H N u ⊆ V \ window (H/2) u := by
      simp only [remote,expanded,contracted,wider,narrower,hub,pow_zero,one_nsmul,
        one_mul,pad,Nat.zero_add]
      exact sdiff_subset_sdiff (window_le _ (by omega)) (window_le _ (by omega))
    simp only [expense,range_zero,sum_empty,add_zero]
    exact base hp ha.homogeneous hb (by omega) (rim_subset H N u) hi ho
  | succ n ih =>
    have hd := depth_fee (h := h) (b := r.length) n
    rw [expense,sum_range_succ,← add_assoc]
    have hx : 16 ≤ (n+1)*h := hh.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact layer hc hr hp ha hD hx (buffered_wider hm hk hd)
      (buffered_remote hm hk hd (by omega)) (fits hm hk (by omega))
      (sdiff_subset.trans (fits hm hk (by omega))) (apart hm hk ht)
      (tree_contracts hc _ _) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
