module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant

/-! When no chain obstructs the insertion the full connected response has precisely the signed low-word covariance, including its vacuum subtraction. -/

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
variable {R} (hs : Contact.Setup F T u)
    (hW : Covariant R F u r X Y W W) (hV : Covariant R F u r X Y V P)
    (hw : Ready F u r X q n w) (hv : Ready F u r Y (R.sphere q) n v)
    (he : (nodes w).image R.item = nodes v)

include hs hW hV hw hv he in
theorem connected_link (hc : tag (w,q) ∉ F.blocked)
    (k : ℕ) (i j : Fin F.ends.count)
    (hi : (nodes (F.lowWord i)).image (Cube.item R.turn) = nodes (F.lowWord j)) :
    Transfer.connected F W V w q i k =
      polarity R.turn.2 w * polarity R.turn.2 (F.lowWord i) *
        Transfer.connected F W P v (R.sphere q) j k := by
  have hw' := hw.shoots hs hc i k
  have hv' := hv.shoots hs (R.clear he hc) j k
  have ht := R.shoot_nodes q k hi
  rw [Transfer.connected,Transfer.connected,hW.read _ _ (component hw') (component hv') ht,
    hV.read _ _ hw.registered.1 hv.registered.1 he,
    hV.read _ _ hw' hv' (by rw [nodes_join,nodes_join,image_union,he,ht]),
    polarity_join,shoot_sign]
  ring

include hs hW hV hw hv he in
theorem plain_link (hd : Turn.Column.uniform F d) (hc : tag (w,q) ∉ F.blocked) :
    Transfer.plain F W V d w q =
      polarity R.turn.2 w * Transfer.plain F W P d v (R.sphere q) := by
  rw [Transfer.plain,Transfer.plain,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_left_comm (polarity ..)]
  exact congrArg (_ * ·) (column hs.fit hd R.turn (polarity R.turn.2 w) _ _
    (same_connected hs hW.left hV.left hw hc k)
    (same_connected hs hW.right hV.right hv (R.clear he hc) k)
    (connected_link hs hW hV hw hv he hc k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
