module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Nesting

/-! The physical product is unchanged if the active windows grow after the history has been evaluated. -/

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

open Acceleration.Start (includeCell includeCell_point)
variable {p q d : ℝ}
set_option maxHeartbeats 800000

theorem window_glue (h : RoomFor r u v w X Y Z) (k : RoomFor r p q d X Y Z)
    (ha : u ≤ p) (hb : v ≤ q) (hc : w ≤ d)
    (η : Wide) (x : Space F u r X) (y : Space F v r Y) :
    window hc (h.glue η x y) = k.glue η (window ha x) (window hb y) := by
  refine N.ext fun f => ?_
  unfold window includeCell RoomFor.glue RoomFor.fuse
  rw [N.eval_reindex,N.eval_push,N.eval_product,N.eval_push,N.eval_product,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun a => ?_)
  rw [N.average_apply,N.pre_apply,N.average_apply,N.eval_reindex]
  refine congrArg (N.eval _ y) (Table.ext fun b => ?_)
  rw [N.slice_apply,N.pull_apply,N.pre_apply,N.pre_apply,N.slice_apply,N.pull_apply]
  rfl

theorem window_passive (h : RoomFor r u v u X Y Z) (k : RoomFor r w v w X Y Z)
    (ha : u ≤ w) (η : Wide) (x : Space F u r X) (y : Space F v r Y) :
    window ha (h.glue η x y) = k.glue η (window ha x) y := by
  rw [window_glue h k ha le_rfl ha,window_refl]

theorem window_active (h : RoomFor r u u u X Y Z) (k : RoomFor r w w w X Y Z)
    (ha : u ≤ w) {x : Space F u r X} {y : Space F u r Y} {z : Space F u r Z}
    (he : Same η z (h.glue η x y)) :
    Same η (window ha z) (k.glue η (window ha x) (window ha y)) := by
  rw [← window_glue h k ha ha ha]
  exact same_window ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
