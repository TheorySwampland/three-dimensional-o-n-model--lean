module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral

/-! Discard a vacant left factor without moving the ordinary sites on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.RoomFor

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000

variable (h : RoomFor r u v w X Y Z) (η : Wide) (T : Space F w r Z →L[ℝ] ℝ)

def restrictRight : Space F v r Y →L[ℝ] ℝ :=
  (T.comp (h.fuse η)).comp (N.product (Support.point η (Support.unit F u r X)))

theorem restrict_right (hA : 1 ≤ F.protect) (ht : Reading η o Placement.empty T)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    Reading η o Placement.empty (h.restrictRight η T) := by
  refine ⟨Parent.tested_right (h.tested η ht.tested) _,?_⟩
  intro a
  let e := Support.unit F u r X
  change T (h.glue η (Support.point η e) (Support.point η a)) = _
  rw [h.point,ht.point]
  refine hi (0,⟨1,one_pos⟩) _ _ ((outside_empty F w r Z).join hA (h.joined (e,a)))
    ((outside_empty F v r Y).join hA a) ?_
  change (nodes (Flow.join Placement.empty (Flow.join Placement.empty a.val))).image _ = _
  rw [Exterior.act_identity,image_id,nodes_join,nodes_join,vacant_nodes,empty_union]

theorem glue_units : h.glue η (Support.point η (Support.unit F u r X))
    (Support.point η (Support.unit F v r Y)) =
      Support.point η (Support.unit F w r Z) := by
  rw [h.point]
  exact congrArg (Support.point η) (Subtype.ext (Seed.Append.join_unit Placement.empty))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.RoomFor
end
