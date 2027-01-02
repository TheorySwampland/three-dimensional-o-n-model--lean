module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Shelf

/-! The two endpoint signs multiply to the old chart sign and the signed matrix weight, independently of which half contains the new point. -/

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

include hW hV in
theorem test_covariant (g : Gate F q) (i j : Pair F) :
    Covariant R F u r X Y (g.test W V (some i)) ((R.moved g).test W P (some j)) := by
  simp only [Gate.test,R.entrance]
  split <;> assumption

include hW hV in
theorem shelf_covariant (g : Gate F q) :
    Covariant R F u r X Y (onShelf g W V) (onShelf (R.moved g) W P) := by
  simp only [onShelf,R.entrance]
  split <;> assumption

include hs hW hV hw hv he hg ih in
theorem half_link (i j : Pair F) (hj : transformed R.turn (pairNodes F i) = pairNodes F j) :
    half g W V d D w n i = polarity R.turn.2 w * pairSign F R.turn i *
      half (R.moved g) W P d D v n j := by
  have ht := R.moved_mem he hg
  rw [half,half,ih _ _ (test_covariant hW hV g i j) _ _ (hw.follow hs hg (some i))
    (hv.follow hs ht (some j)) (R.follow_link g he hj),
    (shelf_covariant hW hV g).read _ _ (hw.shelf hs hg i)
      (hv.shelf hs ht j) (R.shelf_link g he hj),
    mul_mul_mul_comm,pair_sign R.turn hs hw hg i]

include hs hW hV hw hv he hg ih in
theorem expanded_link (hD : Fixed F D R.turn) :
    g.expand W V d D n w =
      polarity R.turn.2 w * (R.moved g).expand W P d D n v := by
  have ht := R.moved_mem he hg
  rw [expand,expand,ih _ _ hV _ _ (hw.follow hs hg none) (hv.follow hs ht none)
    (R.forget_link g he),drop_sign R.turn hs hw hg,mul_sub]
  exact congrArg (_ - ·) (matrix hs.fit hD _ _ _
    (same_half hs hW.left hV.left hw hg d D)
    (same_half hs hW.right hV.right hv ht d D)
    (half_link hs hW hV hw hv he hg ih))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
