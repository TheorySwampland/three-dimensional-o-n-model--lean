module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Idle

/-! Insert on either support under the same width schedule and compare with the full change of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)
open Acceleration.Start (Channel damp price_damp width_lower width_upper width_zero)
open Slot (price price_pos)
open Activation.Record.Union (tensor parallel split idle combine rate rows rows_run rows_push)
variable {η θ : Wide} {D₀ D₁ D₂ : ℝ} {k n p q : ℕ}
    (D : Record F (State I Z F u r X) η θ D₀ W)
    (E : Record F (State J B F u r Y) η θ D₁ W)
    (R : Record F (State I Z F u r (X ∪ Y)) η θ D₂ W)
set_option maxHeartbeats 400000
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable {D E R h} (s : Separate h D E R)
include s

theorem Separate.pair (hk : k < n) (i : ℕ) (x : N (Left × Right))
    {f : Table.Map Both} (hf : Trace.symmetric (R.level n (k+1)) f) :
    N.eval _ (combineAt h (R.level n (k+1)) ((parallel D E n).insert k i x)) f =
      N.eval _ ((R.operation n).insert k i (combineAt h (R.level n k) x)) f := by
  have hl : k < max n W.card := hk.trans_le (le_max_left ..)
  rw [combine_eval,rows_push D E hk,Channel.push_eval]
  simp only [Record.operation,dite_eq_left hl,Channel.push_eval,combine_eval]
  refine congrArg _ (Table.ext fun w => ?_)
  change N.eval _ ((rows D E hk i).run w) _ = _
  rw [rows_run,map_smul,_root_.smul_apply,smul_eq_mul]
  change Record.Union.rate D E n w * N.eval _
    (split D E (R.level n (k+1)) (R.level n (k+1)) i w) (dual h (R.level n (k+1)) f) = _
  rw [s.run (R.level n (k+1)) (width_lower ..) (width_upper ..) i hf w,← mul_assoc,s.rate hk,
    dual,N.pull_apply]
  change _ = chargeAt (R.level n k) w * N.eval _
    (damp F (R.loss n) (R.graph (assemble h w)) • R.run _ i (assemble h w)) f
  rw [map_smul,_root_.smul_apply,smul_eq_mul,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
