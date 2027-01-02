module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test

/-! Reassociate the initial letter, its unvisited neighbors, and the passive exterior under the actual price. Each intermediate region carries its own geometric certificate. -/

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

variable {p q s : ℝ} {M N₀ V : Finset Site}

set_option maxHeartbeats 1000000 in
theorem associate
    (i : RoomFor r v w q Y Z M) (j : RoomFor r u q s X M V)
    (k : RoomFor r u v p X Y N₀) (l : RoomFor r p w s N₀ Z V)
    (η : Wide) (a : Space F u r X) (b : Space F v r Y) (c : Space F w r Z) :
    Same η (j.glue η a (i.glue η b c)) (l.glue η (k.glue η a b) c) := by
  refine same η fun T ht hp => ?_
  rw [← left_apply j,← left_apply l,← left_apply k]
  refine congrFun (Parent.on_points η (tested_left j η ht (i.glue η b c))
    (tested_left k η (tested_left l η ht c) b) ?_) a
  intro x
  rw [left_apply j,left_apply k,left_apply l,← right_apply j,← left_apply i,
    ← left_apply l,← right_apply k]
  let x₀ := Support.point η x
  refine congrFun (Parent.on_points η (tested_left i η (tested_right j η ht x₀) c)
    (tested_right k η (tested_left l η ht c) x₀) ?_) b
  intro y
  rw [left_apply i,right_apply j,right_apply k,left_apply l,← right_apply j,
    ← right_apply i,← right_apply l]
  let y₀ := Support.point η y
  refine congrFun (Parent.on_points η (tested_right i η (tested_right j η ht x₀) y₀)
    (tested_right l η ht (k.glue η x₀ y₀)) ?_) c
  intro z
  dsimp only [x₀,y₀]
  rw [right_apply i,right_apply j,right_apply l,i.point,j.point,k.point,l.point]
  refine hp _ _ ?_
  change nodes (Flow.join x.val (Flow.join y.val z.val)) =
    nodes (Flow.join (Flow.join x.val y.val) z.val)
  simp only [nodes_join,union_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
