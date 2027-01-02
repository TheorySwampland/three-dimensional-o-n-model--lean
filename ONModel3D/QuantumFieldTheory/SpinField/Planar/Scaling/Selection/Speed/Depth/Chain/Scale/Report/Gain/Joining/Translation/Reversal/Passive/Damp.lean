module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Accord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Tensor

/-! A passive reading is repriced on exactly the subdivision used by the active part. -/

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
variable {h D E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}

def lower (hab : a.val ≤ b.val) : Channel Fixed Fixed 1 where
  run y := damp F (b.val-a.val) y.val • N.dirac y
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact ((measurable_damp F _).comp measurable_subtypeVal).mul (Table.measurable f)
  nonneg := zero_le_one
  cost y := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_bound F (sub_nonneg.mpr hab) _)).trans
      (N.norm_dirac_le y)

theorem lower_push (hab : a.val ≤ b.val) (S : Space F v r Y) :
    (lower hab).push S = drop F v r Y hab S := by
  apply N.ext
  intro f
  rw [Channel.push_eval,drop,N.eval_push]
  refine congrArg (N.eval _ S) (Table.ext fun p => ?_)
  change N.eval _ (damp F _ p.val • N.dirac p) f = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,N.pull_apply]
  rfl

theorem drop_same (a : Wide) (S : Space F v r Y) :
    drop F v r Y (le_refl a.val) S = S := by
  apply N.ext
  intro f
  rw [drop,N.eval_push]
  exact congrArg _ (Table.ext fun w => by
    simp only [N.pull_apply,id_eq,sub_self,damp,neg_zero,zero_mul,Real.exp_zero,one_mul])

theorem drop_trans (hab : a.val ≤ b.val) (hb : b.val ≤ θ.val) (S : Space F v r Y) :
    drop F v r Y hab (drop F v r Y hb S) = drop F v r Y (hab.trans hb) S := by
  apply N.ext
  intro f
  simp only [drop,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,damp,← mul_assoc,← Real.exp_add,← add_mul]
  rw [show -(θ.val-b.val) + -(b.val-a.val) = -(θ.val-a.val) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
