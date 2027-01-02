module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Opened

/-! Conclude covariance of the measured local response before either a shell or a volume integral is taken. It uses the same opening depth and the same light-contact scalar table. -/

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
    (he : (nodes w).image R.item = nodes v)

open Passage (SiteInput)
include hs hW hV he in
theorem local_link (hd : Turn.Column.uniform F d) (hD : Fixed F D R.turn)
    (L : Table.Map ℕ) {K K' : ℝ}
    (hw : SiteInput F T K u r X w q) (hv : SiteInput F T K' u r Y v (R.sphere q)) :
    Transfer.localValue F T W V d D L w q =
      polarity R.turn.2 w * Transfer.localValue F T W P d D L v (R.sphere q) := by
  have ht := R.touched_link hs.fit hw.registered.1.1 hv.registered.1.1 he q
  have h := moves hs hW hd hD q T.depth V P hV
  rw [Transfer.localValue,Transfer.localValue]
  by_cases hc : F.touched (tag (w,q)) = 0
  · have hz := ht.symm.trans hc
    rw [ite_eq_left hc,ite_eq_left hz]
    exact h w v (Diamond.ready hs (hw.untouched hc) hw.sound.power)
      (Diamond.ready hs (hv.untouched hz) hv.sound.power) he
  have hz : F.touched (tag (v,R.sphere q)) ≠ 0 := fun hh => hc (ht.trans hh)
  rw [ite_eq_right hc,ite_eq_right hz,ht,
    h _ _ (Diamond.ready hs (hw.changed hs.fit hc) hw.sound.power)
      (Diamond.ready hs (hv.changed hs.fit hz) hv.sound.power) (R.yield_link he F T.finer q),
    yield_sign,mul_left_comm (polarity ..),mul_left_comm (polarity ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
