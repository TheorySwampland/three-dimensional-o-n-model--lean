module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Paint

/-! Every visit starts with the clipped register. Thus clipping the newly painted result has no additional effect on the output, even at exterior placeholder addresses. -/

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

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase measurable_erase)
variable (D : Bare F u r X η θ B) (hv : X ⊆ V)
local notation "Thin" => Mark F u r X
local notation "WideState" => State Empty Unit F u r X
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Record (Scope Equivalent)
open Shield.Frontier.Letter.Activation.Route.Trace (symmetric)

theorem track_le (w : WideState) (p : Site × Fiber F u r X) :
    (Bare.track (erase w).1 p).1 ⊆ X := by
  rw [Bare.track]
  split
  · exact insert_subset ‹_› (erase_le w)
  exact erase_le w

theorem run_paint (a : Wide) (i : ℕ) (w : WideState) :
    (ordinary D hv).run a i w = paint (D.visit a i (erase w)) := by
  apply N.ext
  intro f
  rw [paint_eval]
  change N.eval _ (N.reindex blank measurable_blank (D.visit a i (erase w))) f = _
  rw [N.eval_reindex,Bare.visit,N.eval_reindex,N.eval_reindex]
  exact congrArg _ (Table.ext fun p => by
    rw [N.pre_apply,N.pre_apply,N.pre_apply,narrow_apply,ite_eq_left (track_le w p),one_mul])

theorem paint_equivalent (P : N Thin) :
    Equivalent Prod.fst X erase measurable_erase P (paint P) := by
  intro f hf
  rw [paint_eval]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  rw [narrow_apply,N.pre_apply]
  by_cases hw : w.1 ⊆ X
  · rw [erase_blank w hw,ite_eq_left hw,one_mul]
  rw [ite_eq_right hw,zero_mul,hf w hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
