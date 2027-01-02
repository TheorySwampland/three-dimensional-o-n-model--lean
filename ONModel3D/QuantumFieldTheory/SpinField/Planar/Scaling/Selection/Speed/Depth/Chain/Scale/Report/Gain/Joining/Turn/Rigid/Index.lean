module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Continue

/-! A translation preserves the selected blocking index. The whole opening recursion therefore agrees even on a test that depends on the order of its arguments. -/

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

include hs hW hV hw in
theorem open_ordered (d : Transfer.Vector F) (D : Transfer.Dual F) :
    openValue F W d D n V w q =
      openValue F W d D n P ((displacement z).family w) ((displacement z).sphere q) := by
  induction n generalizing w V P with
  | zero =>
    rw [openValue,openValue]
    exact plain_ordered hs hW hV hw (hw.zero hs) d
  | succ n ih =>
    by_cases hc : tag (w,q) ∈ F.blocked
    · obtain ⟨g,hg,hb⟩ := Diamond.selected hc
      have hg' := (displacement z).moved_mem ((displacement z).node_image w).symm hg
      rw [Gate.raw hg hb,Gate.raw hg' (translate_gate z g hc hb),Gate.expand,Gate.expand]
      refine sum_congr rfl fun b _ => ?_
      rw [fee_ordered hs hW hV hw hg,← shifted_follow]
      exact congrArg (_ * ·) (ih (test_ordered hW hV g b) (hw.follow hs hg b))
    rw [Transfer.open_clear _ _ _ _ _ hc,Transfer.open_clear _ _ _ _ _
      (mt ((displacement z).blocked F w q).mp hc)]
    exact plain_ordered hs hW hV hw hc d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
