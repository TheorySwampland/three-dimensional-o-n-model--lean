module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! Compare the two subdivisions at a level no smaller than both domain sizes. Their prices then coincide at every retained step. -/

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
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000
open Acceleration.Start (drop damp_bound measurable_damp)
open Shield.Frontier.Letter.Activation.Record.Union (tensor tensor_product)
variable {h E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}
open Acceleration.Start (width width_step width_zero)

theorem falling (hθ : η.val < θ.val) (hk : k < n) :
    (width hθ n (k+1)).val ≤ (width hθ n k).val := by
  rw [width_step hθ hk]
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hθ.le) (Nat.cast_nonneg _))

theorem paid_pass (hx : X.card ≤ n) (hk : k < n) (P : N Active) :
    ((marked D).operation n).relax k P = (pass (falling D.room hk)).push P := by
  apply N.ext
  intro f
  change N.eval _ ((marked D).pass (max n X.card) P) f = _
  rw [max_eq_left hx,Record.pass,N.eval_push,Channel.push_eval]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [N.pull_apply,id_eq,pass_apply,width_step D.room hk,sub_sub_cancel]
  rfl

theorem paid_channel (hx : X.card ≤ n) (hk : k < n) (i : ℕ) :
    ((marked D).operation n).insert k i = ((marked D).channel hx hk i).push := by
  simp only [Record.operation,dite_eq_left (hk.trans_le (le_max_left n X.card))]
  exact (show ∀ m (h : X.card ≤ m) (h' : k < m), m = n →
    ((marked D).channel h h' i).push = ((marked D).channel hx hk i).push from
    fun m _ _ e => by subst m; rfl) _ _ _ (max_eq_left hx)

theorem paid_run (hx : X.card ≤ n) (hk : k < n) (i : ℕ) (w : Active) :
    ((marked D).channel hx hk i).run w =
      damp F ((width D.room n k).val - (width D.room n (k+1)).val) w.2.val •
        D.visit (width D.room n (k+1)) i w := by
  have he := congrArg ((width D.room n k).val - ·) (width_step D.room hk)
  rw [he,sub_sub_cancel]
  rfl

theorem paid_exit (hx : X.card ≤ n) (k : ℕ) (P : N Active) :
    (marked D).exit n k P = (pass (width_lower D.room n k)).push P := by
  apply N.ext
  intro f
  change N.eval _ ((marked D).lower
    (show η.val ≤ ((marked D).level n k).val from width_lower ..) P) f = _
  rw [Record.lower,N.eval_push,Channel.push_eval]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [N.pull_apply,id_eq,pass_apply,Record.level,max_eq_left hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
