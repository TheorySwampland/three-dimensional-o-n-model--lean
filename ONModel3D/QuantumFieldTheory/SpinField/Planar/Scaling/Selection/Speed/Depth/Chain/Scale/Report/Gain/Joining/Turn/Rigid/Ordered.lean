module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant

/-! Transport the unblocked response at the original enumeration. A translated nonsymmetric test is compared on each carrier individually. -/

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
def InOrder (z : Point 2) (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (V P : Values) : Prop :=
  ∀ w, Carrier F u r X w → V w = P ((displacement z).family w)

variable (hs : Contact.Setup F T u)
    (hW : InOrder z F u r X W W) (hV : InOrder z F u r X V P)
    (hw : Ready F u r X q n w)

include hs hW hV hw in
theorem plain_ordered (hc : tag (w,q) ∉ F.blocked) (d : Transfer.Vector F) :
    Transfer.plain F W V d w q =
      Transfer.plain F W P d ((displacement z).family w) ((displacement z).sphere q) := by
  rw [Transfer.plain,Transfer.plain]
  refine tsum_congr fun k => congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  have hi := hw.shoots hs hc i k
  rw [Transfer.connected,Transfer.connected,hV _ hi,hV _ hw.registered.1,hW _ (component hi),
    (displacement z).join,shifted_shoot]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
