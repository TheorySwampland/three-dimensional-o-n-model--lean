module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Accord

/-! Stamping the active set commutes with the adjacent product at the input width. Every term bearing a stamp outside the cut vanishes against a legal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Translation.Reversal.Passive (Accord Legal dual)
open Precision.Seed (stamp Mark)

variable {T : Finset Site} {k : ℕ} {h : RoomFor r u v u X Y T}
set_option maxHeartbeats 900000

theorem stamp_pair (Z : Finset Site) {a : Space F u r X} {b : Space F v r Y}
    {q : Space F u r T} (he : Same η q (h.glue η a b)) :
    Accord h η (Precision.Seed.stamp F u r X Z a) b (Precision.Seed.stamp F u r T Z q) := by
  intro f hf
  let g := N.pre (fun w : Fiber F u r T => (Z,w))
    (measurable_const.prodMk measurable_id) f
  have hg : Symmetric η g := by
    intro w y hn
    unfold g
    rw [N.pre_apply,N.pre_apply]
    exact hf.2 (Z,w) (Z,y) rfl hn
  rw [Precision.Seed.stamp,N.eval_reindex]
  refine (he g hg).trans ?_
  rw [RoomFor.glue,RoomFor.fuse,N.eval_push,N.eval_product,N.eval_product,Precision.Seed.stamp,N.eval_reindex]
  refine congrArg (N.eval _ a) (Table.ext fun w => ?_)
  rw [N.average_apply,N.pre_apply,N.average_apply]
  refine congrArg (N.eval _ b) (Table.ext fun y => ?_)
  unfold g
  rw [N.slice_apply,N.slice_apply,N.pull_apply,N.pre_apply,Passive.dual_apply]

theorem stamp_outside (hz : ¬ Z ⊆ X) (a : Space F u r T)
    (f : Table.Map (Mark F u r T)) (hf : Legal X η f) :
    N.eval _ (Precision.Seed.stamp F u r T Z a) f = 0 := by
  rw [Precision.Seed.stamp,N.eval_reindex]
  have he : N.pre (fun w : Fiber F u r T => (Z,w)) (measurable_const.prodMk measurable_id) f = 0 :=
    Table.ext fun w => by rw [N.pre_apply]; exact hf.1 (Z,w) hz
  rw [he,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
