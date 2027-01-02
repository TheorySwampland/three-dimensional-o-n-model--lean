module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Thread

/-! The two shared price schedules permit a single terminal lowering after joining. -/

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

theorem exit_shift {V : Type} [MeasurableSpace V] (L : Record F V η θ D₀ W)
    (hk : k+q ≤ n) (x : N V) : L.exit n (k+q) (L.shift n q x) = L.exit n k x := by
  apply N.ext
  intro f
  let P := fun x => N.eval _ (L.exit n (k+q) (L.shift n q x)) f
  let Q := fun x => N.eval _ (L.exit n k x) f
  have hp : Tested P := by
    simp only [P,Record.exit,ContinuousLinearMap.coe_coe,Record.lower,Record.shift,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  have hq : Tested Q := by
    simp only [Q,Record.exit,ContinuousLinearMap.coe_coe,Record.lower,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (L.tested_point (a := L.level n k) hp hq fun v => ?_) x
  unfold P Q
  rw [L.shift_atom hk]
  change N.eval _ (L.lower _ (L.atom _ v)) f = N.eval _ (L.lower _ (L.atom _ v)) f
  rw [L.lower_atom,L.lower_atom]

variable {D E R h} (s : Separate h D E R)
include s in
theorem Separate.end_pair (n k : ℕ) (x : N Left) (y : N Right) :
    R.exit n k (combineAt h (R.level n k) (N.product x y)) =
      combineAt h η (N.product (D.exit n k x) (E.exit n k y)) := by
  let t := (R.level n k).val-η.val
  have ht : η.val = (R.level n k).val - t := (sub_sub_cancel ..).symm
  apply N.ext
  intro f
  simp only [Record.exit,ContinuousLinearMap.coe_coe,Record.lower,N.eval_push,combine_eval,N.eval_product]
  refine congrArg (N.eval _ x) (Table.ext fun v => ?_)
  rw [N.average_apply,N.pull_apply,id_eq,N.average_apply,N.eval_push,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  have hs (c : ℝ) (g : Table.Map Right) : (c • g) w = c * g w := rfl
  rw [N.slice_apply,dual_apply,N.pull_apply,id_eq,hs,N.pull_apply,id_eq,
    N.slice_apply,dual_apply]
  have hz := (congrArg (· * f (assemble h (v,w))) (chargeAt_damp h _ _ ht (v,w))).symm
  simp only [chargeAt,mul_assoc] at hz
  rw [s.left,s.right,s.joined]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
