module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Dual

/-! With the empty observer, the untouched factor is already represented by the clipped ordinary point. Changing just its redundant tag is invisible in the paired integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u u u X Y (X ∪ Y)) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ C)
    {K : ℝ} (R : Bare F u r (X ∪ Y) η θ K)
local notation "A₁" => Mark F u r X
local notation "A₂" => Mark F u r Y
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase)
local notation "B₁" => State Empty Unit F u r X
local notation "B₂" => State Empty Unit F u r Y
local notation "B₀" => State Empty Unit F u r (Trace.combinedSet X Y)
variable {h D E R}

theorem left_point (h : RoomFor r u u u X Y (X ∪ Y))
    (a : Wide) (f : Table.Map B₀) (P : N A₁) (z : B₂) :
    N.eval _ (N.product (paint P) (N.dirac z)) (Trace.dual h a f) =
      N.eval _ (N.product P (N.dirac (erase z))) (both h a (narrow f)) := by
  rw [← dual_pair,paint_point,N.eval_product,N.eval_product]
  refine congrArg (N.eval _ _) (Table.ext fun w => ?_)
  rw [N.average_apply,N.average_apply,N.eval_dirac,N.eval_dirac,
    N.slice_apply,N.slice_apply,Trace.dual_apply,Trace.dual_apply,paint_snd]
  rfl

theorem right_point (h : RoomFor r u u u X Y (X ∪ Y))
    (a : Wide) (f : Table.Map B₀) (w : B₁) (Q : N A₂) :
    N.eval _ (N.product (N.dirac w) (paint Q)) (Trace.dual h a f) =
      N.eval _ (N.product (N.dirac (erase w)) Q) (both h a (narrow f)) := by
  rw [← dual_pair,paint_point,N.eval_product,N.eval_product,N.eval_dirac,N.eval_dirac,
    N.average_apply,N.average_apply]
  refine congrArg (N.eval _ _) (Table.ext fun z => ?_)
  rw [N.slice_apply,N.slice_apply,Trace.dual_apply,Trace.dual_apply,paint_fst]
  rfl

theorem erase_join (h : RoomFor r u u u X Y (X ∪ Y)) (w : B₁) (z : B₂) :
    erase (Trace.assemble h (w,z)) =
      ((erase w).1 ∪ (erase z).1,h.joined ((erase w).2,(erase z).2)) :=
  Prod.ext (Trace.tracked_assemble h w z) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
