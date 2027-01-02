module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Pressure.Packet

/-! After the slot sums each packet is the same graph on the board and in the charged table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Finset Network Network.Flow Acceleration
open Support (Space Fiber Layout)
open Letter.Period.Magnetic
open Initial (Tested)
open Exterior (Reading Separate product_separate)
open Register (Packet support)
open Cluster (Scheme site)
open Translation.Reversal.Direct
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {D : Finset (Finset Site)} (g : Scheme F u r H δ m n)
    (η : Wide) (h : Packet H D)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "v₀" => r*(1/2+δ)
local notation "site₀" => site h
local notation "layout₀" => Stack.layout g h
local notation "lift₀" => Bundle.extend F r g.room

variable {o : F.Tables} {v : Stack.Tape}
    {T : Space F (r*(1/2+δ)) r (Register.support D) →L[ℝ] ℝ}

local notation "f₀" => Flow.value F.cost F.period_pos o η.width

theorem lifted_read (hv : Stack.Matches F η v f₀) (ht : Reading η o Placement.empty T)
    (x : ∀ i, Space F (v₀) r (site₀ i)) :
    Stack.value g η h v (fun i => lift₀ (site₀ i) (x i)) =
      T ((Raise.occupied g h).product η g.protect (g.room.trans_lt g.small) x) := by
  let R := (N.eval _).flip (Stack.project g η (Register.support D) v)
  have hR : Tested R := ⟨_,fun _ => rfl⟩
  have hp := lifted_separate g η h hR
  have hq := product_separate (Raise.occupied g h) g.protect
    (g.room.trans_lt g.small) ht.tested η
  refine congrFun (hp.agree η hq fun w => ?_) x
  simp only [Bundle.extend,Start.includeCell_point,Layout.product_point,ht.point,
    Recovery.Full.empty_join]
  exact (Stack.project_point g η _ v).trans (hv _)

theorem right_input {v' : ℝ} {X Y Z : Finset Site} {u' : ℝ} (b : RoomFor r u v' u' X Y Z)
    {Q : Space F u' r Z →L[ℝ] ℝ} (hq : Reading η o Placement.empty Q) :
    Reading η o Placement.empty (b.restrictRight η Q) := by
  refine ⟨Calibration.Parent.tested_right (b.tested η hq.tested) _,?_⟩
  intro w
  change Q (b.glue η (Support.point η (Support.unit F u r X)) (Support.point η w)) = _
  rw [b.point,hq.point]
  exact congrArg (fun f => f₀ (Flow.join Placement.empty f)) (Recovery.Full.empty_join _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
