module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Vacant

/-! For the initial board the retained graph is a unit in the empty region. Its adjoining price is retained exactly on every symmetric reading. -/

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

theorem glue_left (h : RoomFor r u v w X Y Z) (η : Wide) (y : Space F v r Y)
    {x z : Space F u r X} (he : Same η x z) :
    Same η (h.glue η x y) (h.glue η z y) := by
  refine same η fun T ht hp => ?_
  rw [← right_apply,← right_apply h η z]
  refine congrFun (Parent.on_points η (tested_right h η ht x) (tested_right h η ht z) ?_) y
  intro b
  rw [right_apply,right_apply,← left_apply,← left_apply h η z _]
  refine test he (tested_left h η ht (Support.point η b)) ?_
  intro a c ha
  rw [left_apply,left_apply,h.point,h.point]
  refine hp _ _ ?_
  change nodes (Flow.join a.val b.val) = nodes (Flow.join c.val b.val)
  rw [nodes_join,nodes_join,ha]

theorem unit_left (h : RoomFor r u v v ∅ Y Y) (η : Wide) (y : Space F v r Y) :
    Same η (h.glue η (Support.point η (Support.unit F u r ∅)) y) y := by
  refine same η fun T ht hp => ?_
  rw [← right_apply]
  refine congrFun (Parent.on_points η (tested_right h η ht _) ht ?_) y
  intro b
  rw [right_apply,h.point]
  refine hp _ _ ?_
  change nodes (Flow.join (Support.unit F u r ∅).val b.val) = _
  rw [nodes_join,node_unit,empty_union]

theorem retain (e : X = Y) (k : RoomFor r u u u ∅ X Y)
    (j : RoomFor r u v u X (Z \ X) Z) (l : RoomFor r u v u Y (Z \ Y) Z) (η : Wide)
    {x p : Space F u r X} (hs : Same η x p)
    (q : ∀ U : Finset Site, U ⊆ Z → Space F v r U) :
    Same η (j.glue η x (q _ j.snd))
      (l.glue η (k.glue η (Support.point η (Support.unit F u r ∅)) p) (q _ l.snd)) := by
  subst Y
  exact glue_left _ _ _ (hs.trans (unit_left k η p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
