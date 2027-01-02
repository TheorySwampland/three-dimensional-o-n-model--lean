module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Advance

/-! Combine the two idle charges before evaluating the current reading. -/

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

theorem Separate.idle (hk : k < n) (x : N (Left × Right)) (f : Table.Map Both) :
    N.eval _ (combineAt h (R.level n (k+1)) ((parallel D E n).relax k x)) f =
      N.eval _ ((R.operation n).relax k (combineAt h (R.level n k) x)) f := by
  change _ = N.eval _ (R.pass _ (combineAt h (R.level n k) x)) f
  rw [combine_eval,parallel,Channel.push_eval,Record.pass,N.eval_push,combine_eval]
  refine congrArg _ (Table.ext fun w => ?_)
  change N.eval _ (N.product
    (damp F (D.loss n) (D.graph w.1) • N.dirac w.1)
    (damp F (E.loss n) (E.graph w.2) • N.dirac w.2)) _ = _
  simp only [map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,smul_eq_mul]
  simp only [dual,N.pull_apply,id_eq,chargeAt]
  rw [mul_left_comm (damp F (E.loss n) (E.graph w.2))]
  have hz := congrArg (· * f (assemble h w)) (s.rate hk w)
  simp only [Record.Union.rate,Record.loss,chargeAt,mul_assoc] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
