module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Double

/-! The two local stamps record their union before the product is evaluated. -/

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

open Translation.Reversal.Passive (Joins Legal both)
open Precision.Seed (stamp Mark)
variable {T : Finset Site} {k : ℕ} {h : RoomFor r u u u X Y (X ∪ Y)}
set_option maxHeartbeats 1000000

theorem stamp_join {Z T : Finset Site} (hz : Z ⊆ X) (ht : T ⊆ Y)
    {a : Space F u r X} {b : Space F u r Y} {q : Space F u r (X ∪ Y)}
    (he : Same η q (h.glue η a b))
    (f : Table.Map (Mark F u r (X ∪ Y))) (hf : Legal (X ∪ Y) η f) :
    N.eval _ (Precision.Seed.stamp F u r (X ∪ Y) (Z ∪ T) q) f =
      N.eval _ (N.product (Precision.Seed.stamp F u r X Z a) (Precision.Seed.stamp F u r Y T b))
        (both h η f) := by
  let g := N.pre (fun w : Fiber F u r (X ∪ Y) => (Z ∪ T,w))
    (measurable_const.prodMk measurable_id) f
  have hg : Symmetric η g := by
    intro w y hn
    unfold g
    rw [N.pre_apply,N.pre_apply]
    exact hf.2 (Z ∪ T,w) (Z ∪ T,y) rfl hn
  rw [Precision.Seed.stamp,N.eval_reindex]
  refine (he g hg).trans ?_
  rw [RoomFor.glue,RoomFor.fuse,N.eval_push,N.eval_product,N.eval_product,
    Precision.Seed.stamp,N.eval_reindex]
  refine congrArg (N.eval _ a) (Table.ext fun w => ?_)
  rw [N.average_apply,N.pre_apply,N.average_apply,Precision.Seed.stamp,N.eval_reindex]
  refine congrArg (N.eval _ b) (Table.ext fun y => ?_)
  unfold g
  rw [N.slice_apply,N.pull_apply,N.pre_apply,N.pre_apply,N.slice_apply,Passive.both_apply]
  exact (ite_eq_left (show Z ⊆ X ∧ T ⊆ Y from ⟨hz,ht⟩)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
