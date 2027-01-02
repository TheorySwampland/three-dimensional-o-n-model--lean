module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position

/-! The filtered inner and outer diagrams can each be compared on unordered nodes before inserting the representative words. No split has been identified merely by the center of the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}

theorem each_nodes {Y : Type} (f : Y → Item → Item) (y : Y) (w : Flow.Family) :
    nodes (each f y w) = (nodes w).image (f y) := by
  rw [nodes,nodes,image_image]
  rfl

theorem inner_eq (h : nodes w = nodes v) (B : ℝ) (p : Flow.Sphere) :
    nodes (innerPart B p w) = nodes (innerPart B p v) := by
  rw [innerPart,innerPart,each_nodes,each_nodes,sift_nodes,sift_nodes,h]

theorem outer_eq (h : nodes w = nodes v) (B : ℝ) (hB : 0 < B) (p : Flow.Sphere) :
    nodes (outerPart B hB p w) = nodes (outerPart B hB p v) := by
  rw [outerPart,outerPart,each_nodes,each_nodes,sift_nodes,sift_nodes,h]

theorem inner_link (he : (nodes w).image R.item = nodes v) (B : ℝ) (p : Flow.Sphere) :
    (nodes (innerPart B p w)).image R.item = nodes (innerPart B (R.sphere p) v) := by
  rw [← R.node_image,← R.inner]
  exact inner_eq ((R.node_image w).trans he) B _

theorem outer_link (he : (nodes w).image R.item = nodes v) (B : ℝ) (hB : 0 < B)
    (p : Flow.Sphere) :
    (nodes (outerPart B hB p w)).image R.item = nodes (outerPart B hB (R.sphere p) v) := by
  rw [← R.node_image,← R.outer]
  exact outer_eq ((R.node_image w).trans he) B hB _

theorem forget_link (g : Gate F q) (he : (nodes w).image R.item = nodes v) :
    (nodes (g.follow none w)).image R.item = nodes ((R.moved g).follow none v) := by
  simp only [Gate.follow,unmark,nodes_join,image_union,R.inner_link he,R.outer_link he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
