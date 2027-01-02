module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Half
import Mathlib.Tactic.Linarith

/-! Pass the depth reserve to the charged transition on its actual interval, starting at the observation level. -/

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

theorem after_start (hi : i ≤ j)
    (h : Prune.Covered (A:=A) (M:=U) hp d pad P Q (envelope m (M+1) q K j) k J X I)
    {b a : ℝ} (hk : b+a ≤ k) :
    Prune.Covered (A:=A) (M:=U) hp d pad P Q
      (envelope m M q (K * (W^(i/2))⁻¹) j)
      (b + price m a (j-i/2) p) J X I := by
  intro x
  apply le_of_mul_le_mul_left _ (Real.exp_pos (toll m (j-i/2) p * size p.1))
  refine le_trans ?_ ((h x).trans ?_)
  · simp only [mul_sum]
    refine sum_le_sum fun z _ => sum_le_sum fun y _ => sum_le_sum fun w _ => ?_
    rw [half_scalar z pad P Q hi (mem_packets.mp hp).2,abs_mul,
      abs_of_pos (Real.exp_pos _),mul_assoc]
  rw [← Real.exp_add,Real.exp_le_exp,price]
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (size p.1))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
