module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Step

/-! Transfer the complete finite opening recursion using the same measured matrix and low-word vector. The chosen gate is transported geometrically, with order independence used at the target. -/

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
    (hw : Ready F u r X q (n+1) w) (hv : Ready F u r Y (R.sphere q) (n+1) v)
    (he : (nodes w).image R.item = nodes v)
    (hg : g.item ∈ nodes w)
    (ih : Moves R F u r X Y W d D q n)

include hs hW in
theorem moves (hd : Turn.Column.uniform F d) (hD : Fixed F D R.turn) (q : Flow.Sphere)
    (n : ℕ) : Moves R F u r X Y W d D q n := by
  induction n with
  | zero =>
    intro V P hV w v hw hv he
    rw [openValue,openValue]
    exact plain_link hs hW hV hw hv he hd (hw.zero hs)
  | succ n ih =>
    intro V P hV w v hw hv he
    by_cases hc : tag (w,q) ∈ F.blocked
    · obtain ⟨g,hg,hb⟩ := Diamond.selected hc
      rw [Gate.raw hg hb,(Diamond.order hs hW.right d D (R.sphere q) n).2 P hV.right v hv
        (R.moved g) (R.moved_mem he hg)]
      exact expanded_link hs hW hV hw hv he hg ih hD
    rw [Transfer.open_clear _ _ _ _ _ hc,Transfer.open_clear _ _ _ _ _ (R.clear he hc)]
    exact plain_link hs hW hV hw hv he hd hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
