module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Budget
import Mathlib.Tactic.Linarith

/-! Transfer the complete absolute incoming bound to one lower activity exponent. The recovered factor counts the actual number of components, including all corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll

open Finset Turn
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Register (Packet size width_real)
open Precision.Circuit
open Draw (Marked)
open scoped Classical
variable {m M i j l : ℕ} {H K k q : ℝ} {p : Marked}
local notation "W" => (width m:ℝ)
set_option maxHeartbeats 900000

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Roster (Words)
open Regroup (options)
open Letter.Period.Magnetic.Packing (Grid)
variable {B : Type} [Fintype B] {A U X I : Finset Site} {J : Finset (Grid m)}
    (v : ↥(options m (A \ U) p)) (pad : B) (P : Site → Word B m → Law B)
    (Q : Word B m → Law B)

open Network Network.Flow
open Calibration.Parent (Entries)
open Translation.Packet (packets mem_packets)
variable {κ : Type} {F : Frame κ} {δ r : ℝ} {Y Z : Finset Site}
    (hp : p.1 ∈ packets H (Board.available H Y Z)) (d : Entries B F (r*(1/2+δ)) r)

theorem budget (h : Prune.Covered (A := A) (M := U) hp d pad P Q
      (envelope m (M+l) q K i) k J X I)
    {k' : ℝ} (hk : k' ≤ k + toll m (l*i) p) :
    Prune.Covered (A := A) (M := U) hp d pad P Q (envelope m M q K i) k' J X I := by
  intro x
  apply le_of_mul_le_mul_left _ (Real.exp_pos (toll m (l*i) p * size p.1))
  refine le_trans ?_ ((h x).trans ?_)
  · simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    rw [scalar a pad P Q (mem_packets.mp hp).2,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (size p.1))]

theorem weaken (h : Prune.Covered (A := A) (M := U) hp d pad P Q
      (envelope m M q K i) k J X I)
    {k' : ℝ} (hk : k' ≤ k) :
    Prune.Covered (A := A) (M := U) hp d pad P Q (envelope m M q K i) k' J X I :=
  fun x => (h x).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hk) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
