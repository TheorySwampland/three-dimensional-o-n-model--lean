module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Branch

/-! Repeated template indices with identical unit words give identical unordered diagrams on the continuing and the stationary half. -/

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

theorem inside_same (g : Gate F q) (w : Flow.Family) (he : pairNodes F i = pairNodes F j) :
    nodes (g.inside i w) = nodes (g.inside j w) := by
  have ha : nodes ((F.ends.outer i.1).at F.ends.unit Frame.unit) =
      nodes ((F.ends.outer j.1).at F.ends.unit Frame.unit) := congrArg Prod.fst he
  rw [Gate.inside,Gate.inside,nodes_join,nodes_join,pattern_nodes,
    pattern_nodes (F.ends.outer j.1),ha]

theorem outside_same (g : Gate F q) (w : Flow.Family) (he : pairNodes F i = pairNodes F j) :
    nodes (g.outside i w) = nodes (g.outside j w) := by
  have ha : nodes ((F.ends.inner i.2).at F.ends.unit Frame.unit) =
      nodes ((F.ends.inner j.2).at F.ends.unit Frame.unit) := congrArg Prod.snd he
  rw [Gate.outside,Gate.outside,nodes_join,nodes_join,pattern_nodes,
    pattern_nodes (F.ends.inner j.2),ha]

theorem follow_same (g : Gate F q) (w : Flow.Family) (he : pairNodes F i = pairNodes F j) :
    nodes (g.follow (some i) w) = nodes (g.follow (some j) w) := by
  rw [Gate.follow,Gate.follow]
  split
  · exact inside_same g w he
  exact outside_same g w he

theorem shelf_same (g : Gate F q) (w : Flow.Family) (he : pairNodes F i = pairNodes F j) :
    nodes (g.shelf i w) = nodes (g.shelf j w) := by
  rw [Gate.shelf,Gate.shelf]
  split
  · exact outside_same g w he
  exact inside_same g w he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
