module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Ordered

/-! Each cut has the identical branch charge after displacement. The price of the waiting side appears at this actual cut. -/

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
variable {z : Point 2}
variable (hs : Contact.Setup F T u)
    (hW : InOrder z F u r X W W) (hV : InOrder z F u r X V P)
    (hw : Ready F u r X q n w) (hg : g.item ∈ nodes w)

include hW hV in
theorem test_ordered (g : Gate F q) (b : Diamond.Branch F) :
    InOrder z F u r X (g.test W V b) (((displacement z).moved g).test W P b) := by
  cases b with
  | none => exact hV
  | some a =>
    simp only [Gate.test,entrance]
    split
    · exact hW
    exact hV

include hs hW hV hw hg in
theorem fee_ordered (D : Transfer.Dual F) (b : Diamond.Branch F) :
    g.fee W V D w b =
      ((displacement z).moved g).fee W P D ((displacement z).family w) b := by
  cases b with
  | none => rfl
  | some a =>
    have hi := hw.shelf hs hg a
    simp only [Gate.fee,entrance,← shifted_shelf]
    split
    · rw [hV _ hi]
    rw [hW _ hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
