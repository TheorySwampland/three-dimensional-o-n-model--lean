module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Cut

/-! At the chosen mark, translation preserves each side of the cut, its enumeration, the continuation and the exact resting graph. -/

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
variable (z : Point 2)

theorem translate_gate (g : Gate F q) (h : tag (w,q) ∈ F.blocked)
    (he : g.ball = F.gate (tag (w,q))) :
    ((displacement z).moved g).ball =
      F.gate (tag ((displacement z).family w,(displacement z).sphere q)) := by
  rw [(displacement z).gate h,← he]
  rfl

theorem shifted_inside (g : Gate F q) (a : Pair F) (w : Flow.Family) :
    (displacement z).family (g.inside a w) =
      ((displacement z).moved g).inside a ((displacement z).family w) := by
  rw [Gate.inside,Gate.inside,join,← inner,shifted_pattern]
  rfl

theorem shifted_outside (g : Gate F q) (a : Pair F) (w : Flow.Family) :
    (displacement z).family (g.outside a w) =
      ((displacement z).moved g).outside a ((displacement z).family w) := by
  rw [Gate.outside,Gate.outside,join,← outer,shifted_pattern]
  rfl

theorem shifted_follow (g : Gate F q) (a : Diamond.Branch F) (w : Flow.Family) :
    (displacement z).family (g.follow a w) =
      ((displacement z).moved g).follow a ((displacement z).family w) := by
  cases a with
  | none =>
    rw [Gate.follow,Gate.follow,unmark,unmark,join,← inner,← outer]
    rfl
  | some a =>
    simp only [Gate.follow,entrance]
    split
    · exact shifted_inside z g a w
    exact shifted_outside z g a w

theorem shifted_shelf (g : Gate F q) (a : Pair F) (w : Flow.Family) :
    (displacement z).family (g.shelf a w) =
      ((displacement z).moved g).shelf a ((displacement z).family w) := by
  simp only [Gate.shelf,entrance]
  split
  · exact shifted_outside z g a w
  exact shifted_inside z g a w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
