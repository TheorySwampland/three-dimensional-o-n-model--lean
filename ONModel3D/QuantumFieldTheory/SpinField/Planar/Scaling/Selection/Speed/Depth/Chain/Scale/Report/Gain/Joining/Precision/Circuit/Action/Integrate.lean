module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Hidden

/-! Sum the complete layer by its visible words and the verified vacuum trace on the complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Roster (Words pull)
open Letter.Period.Magnetic.Report (vacuum)
variable {C : Type} {E : Finset Site} {i : Site}
    {S : Finset Port}
    (z : Input F u v r B) (W : C → Slot.Mass F u)
open Board (available vacant)
open Translation.Packet (packets mem_packets)
open Roster (Ledger rest)
variable (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (pad : C)
    (he : E ⊆ vacant U B D)
    (x y : Words C U)
    (hy : ∀ i : ↥U, i.val ∉ E → x i = y i)
variable {I : Type} [Fintype I] [DecidableEq I] {b : I → Finset Site}
    (hl : Ledger U b)

local notation "R" => rest U b

variable [Fintype C] {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (ht : Tested T) (hr : rest U b ⊆ vacant U B D)
    (hw : ∑ a, W a = vacuum F u η)
    (f q : (∀ j, Words C (b j)) → ℝ)

include ht hr hw in
theorem integrate
    (hq : ∀ x, T (sheet g l η hB hd
      (silenced η ((R).image Port.letter) (data hB old d W x pad))) = q (showWord hl x)) :
    (∑ x : Words C U, T (Board.board g l η hB hd old d W x) * f (showWord hl x)) =
      ∑ y, q y * f y := by
  rw [← (hl.equiv C).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [show_fill,← sum_mul]
  rw [hidden g l η W hB hd old d pad hl ht hr hw,hq,show_fill]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
