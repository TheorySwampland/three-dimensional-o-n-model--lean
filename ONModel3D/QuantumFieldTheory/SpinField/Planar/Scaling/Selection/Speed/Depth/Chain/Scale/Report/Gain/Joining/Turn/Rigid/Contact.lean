module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Legal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Fragment

/-! On rotated unordered inputs there is one and the same integer number of touched sites. Refinement commutes with the motion on the full set of nodes. -/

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

theorem touched_link (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hv : Legal F.protect F.ratio.val v.2) (he : (nodes w).image R.item = nodes v)
    (q : Flow.Sphere) :
    F.touched (tag (w,q)) = F.touched (tag (v,R.sphere q)) := by
  rw [← R.touched F w q,Diamond.touched hf (R.legal hw),Diamond.touched hf hv,R.node_image,he]

theorem yield_link (he : (nodes w).image R.item = nodes v) (F : Frame κ)
    (m : ℕ) (q : Flow.Sphere) :
    (nodes (F.yielded m (tag (w,q))).1).image R.item =
      nodes (F.yielded m (tag (v,R.sphere q))).1 := by
  rw [← R.node_image,← R.yielded,Diamond.yielded,Diamond.yielded,R.node_image,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
