module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer

/-! The outer template series on an enclosing sphere, with the disconnected term retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable [MeasurableSpace κ] {d : ℕ} {o : F.Tables} {M : Motor F T d o}
set_option maxHeartbeats 950000

open Flow.Joint.Density (paid)
open Room (Enclosure)

namespace Material

variable (H : Material M W) (hw : Enclosure F w q) (hz : Enclosure F z q)
    (he : nodes w = nodes z)
include H hw hz he

theorem crest (b : Fin F.ends.count) :
    (F.crest o b true).form W (w,q) = (F.crest o b true).form W (z,q) := by
  rw [Frame.crest]
  refine tally (H.ample.crown_price H.fit w q b) (H.ample.crown_price H.fit z q b) fun n => ?_
  refine H.identical _ _ (hw.crown H.fit H.placement b n) (hz.crown H.fit H.placement b n) ?_
  simp only [nodes_join,Frame.crown,he]

theorem swing (b : Fin F.ends.count) :
    (F.swing o b).form W (w,q) = (F.swing o b).form W (z,q) := by
  let X := (F.read o (Prod.fst : Hulled → Flow.Family) measurable_fst).weigh
    (F.crest o b false) rfl
  let Y := F.scale X F.hulled (fun _ => -1) measurable_const
  have hh (t : Flow.Family) : Y.form W (t,q) = -1 * (W t * (F.crest o b false).form W (t,q)) :=
    Flow.Joint.Density.paid W X F.hulled (fun _ => -1) measurable_const (t,q) (H.ample.drop t q (show |(-1:ℝ)| ≤ 1 by rw [abs_neg,abs_one]))
  have hc : (F.crest o b false).form W (w,q) = (F.crest o b false).form W (z,q) := by
    rw [Frame.crest]
    exact tally (H.ample.vacant_price H.fit w q b) (H.ample.vacant_price H.fit z q b)
      (fun _ => rfl)
  rw [Frame.swing,Symbol.sum]
  dsimp only
  rw [Fintype.sum_bool,Fintype.sum_bool]
  change (F.crest o b true).form W (w,q) + Y.form W (w,q) =
    (F.crest o b true).form W (z,q) + Y.form W (z,q)
  rw [hh,hh,hc,H.identical _ _ hw.proper hz.proper he,H.crest hw hz he b]

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
