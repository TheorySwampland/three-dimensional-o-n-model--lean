module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Fragment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pair

/-! The two ordered templates of a matrix term travel on opposite sides of the opening. Both resulting node sets match when the two unit templates do. -/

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
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}

theorem inside_link (g : Gate F q) (he : (nodes w).image R.item = nodes v)
    (ha : transformed R.turn (pairNodes F i) = pairNodes F j) :
    (nodes (g.inside i w)).image R.item = nodes ((R.moved g).inside j v) := by
  rw [Gate.inside,Gate.inside,nodes_join,nodes_join,image_union,R.inner_link he,
    R.pattern_link g.ball (p := F.ends.unit) (t := F.ends.outer i.1)
      (t' := F.ends.outer j.1) (congrArg Prod.fst ha)]
  rfl

theorem outside_link (g : Gate F q) (he : (nodes w).image R.item = nodes v)
    (ha : transformed R.turn (pairNodes F i) = pairNodes F j) :
    (nodes (g.outside i w)).image R.item = nodes ((R.moved g).outside j v) := by
  rw [Gate.outside,Gate.outside,nodes_join,nodes_join,image_union,R.outer_link he,
    R.pattern_link g.ball (p := F.ends.unit) (t := F.ends.inner i.2)
      (t' := F.ends.inner j.2) (congrArg Prod.snd ha)]
  rfl

theorem follow_link (g : Gate F q) (he : (nodes w).image R.item = nodes v)
    (ha : transformed R.turn (pairNodes F i) = pairNodes F j) :
    (nodes (g.follow (some i) w)).image R.item =
      nodes ((R.moved g).follow (some j) v) := by
  simp only [Gate.follow,R.entrance]
  split
  · exact R.inside_link g he ha
  exact R.outside_link g he ha

theorem shelf_link (g : Gate F q) (he : (nodes w).image R.item = nodes v)
    (ha : transformed R.turn (pairNodes F i) = pairNodes F j) :
    (nodes (g.shelf i w)).image R.item = nodes ((R.moved g).shelf j v) := by
  simp only [Gate.shelf,R.entrance]
  split
  · exact R.outside_link g he ha
  exact R.inside_link g he ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
