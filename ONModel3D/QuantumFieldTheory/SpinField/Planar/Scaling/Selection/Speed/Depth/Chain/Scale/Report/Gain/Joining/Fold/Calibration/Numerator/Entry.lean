module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Numerator.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Board

/-! Measure a prescribed first slot and any remote packet before or after widening on their common physical chart. -/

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

open Shield.Final.Frozen (Row)

open Shield.Final.Frozen.Native (entry room)
open Translation.Packet (packets mem_packets outside)
open Translation.Reversal
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)

variable {o : F.Tables} {v : Stack.Tape} {M U : Finset Site}
    {T : Space F (r*(1/2+δ)) r (M ∪ Register.support D) →L[ℝ] ℝ}

local notation "f₀" => Flow.value F.cost F.period_pos o η.width

theorem native_packet (hv : Stack.Matches F η v f₀)
    (ht : Reading η o Placement.empty T)
    (hd : D ∈ packets H (outside H U M))
    (hr : RoomFor r (v₀) (v₀) (v₀) M (Register.support D) (M ∪ Register.support D))
    (a : Space F (v₀) r M) (y : Row F u r) (z : ∀ X, Space F (v₀) r X)
    (he : ∀ X ∈ D, lift₀ X (z X) = y X) :
    entry g hd η v (lift₀ M a) y =
      T (hr.glue η a ((Raise.occupied g (mem_packets.mp hd).2).product η g.protect
        (g.room.trans_lt g.small) (fun i => z (site (mem_packets.mp hd).2 i)))) := by
  let P := M ∪ Register.support D
  let R := ((N.eval _).flip (Stack.project g η P v)).comp (lift₀ P)
  have hR : Tested R := by
    unfold R Bundle.extend Start.includeCell
    exact ⟨_,fun z => N.eval_reindex _ _ z _⟩
  have hq : (R : Space F (v₀) r P → ℝ) = T := by
    refine Calibration.Parent.on_points η hR ht.tested fun w => ?_
    rw [ht.point,empty_join]
    simp only [R,ContinuousLinearMap.comp_apply,Bundle.extend,Start.includeCell_point]
    exact (Stack.project_point _ _ _ _).trans (hv _)
  rw [Shield.Final.Frozen.Native.entry,occupied_row g η (mem_packets.mp hd).2 y z he]
  refine Eq.trans ?_ (congrFun hq _)
  exact congrArg (fun a' => N.eval _ a' (Stack.project g η P v))
    (Origin.window_glue hr (room g hd) g.room g.room g.room η a _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
