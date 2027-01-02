module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Local

/-! Displace the measured response, including the light-contact contribution, for arbitrary tested functions at every admissible insertion point. -/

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

include hs hW hV in
theorem local_ordered {K : ℝ} (d : Transfer.Vector F) (D : Transfer.Dual F)
    (L : Table.Map ℕ) (hw : Passage.SiteInput F T K u r X w q) :
    Transfer.localValue F T W V d D L w q =
      Transfer.localValue F T W P d D L ((displacement z).family w)
        ((displacement z).sphere q) := by
  rw [Transfer.localValue,Transfer.localValue,touched]
  by_cases hc : F.touched (tag (w,q)) = 0
  · rw [ite_eq_left hc,ite_eq_left hc]
    exact open_ordered hs hW hV (Diamond.ready hs (hw.untouched hc) hw.sound.power) d D
  rw [ite_eq_right hc,ite_eq_right hc,yielded]
  exact congrArg (_ * ·) (congrArg (_ * ·)
    (open_ordered hs hW hV (Diamond.ready hs (hw.changed hs.fit hc) hw.sound.power) d D))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
