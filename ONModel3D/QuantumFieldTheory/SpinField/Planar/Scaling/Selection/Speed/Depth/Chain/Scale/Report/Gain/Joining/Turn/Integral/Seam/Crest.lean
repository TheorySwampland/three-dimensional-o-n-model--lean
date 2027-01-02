module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Count

/-! Sum both outer series on their actual price gates. The disconnected series still carries the full sign of the template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

namespace Covariance

variable (H : Covariance M W) (R : Rigid)
    (hw : Room.Enclosure F w q) (hv : Room.Enclosure F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2))

include H hw hv h

theorem bare_crest :
    (F.crest o i false).form W (w,q) = polarity R.turn.2 (F.topWord i Frame.unit.2) *
      (F.crest o j false).form W (v,R.sphere q) := by
  rw [Frame.crest,Frame.crest]
  refine Tally.count _ _ ?_ ?_ _ ?_
  · exact fun n => Weight.trim_eq (H.ample.vacant_price H.fit w q i n)
  · exact fun n => Weight.trim_eq (H.ample.vacant_price H.fit v (R.sphere q) j n)
  intro n
  rw [← crown_sign F R.turn i w q n]
  exact H.value R (Room.crown_proper H.fit H.placement hw.power w i n)
    (Room.crown_proper H.fit H.placement hv.power v j n) (crown_move R w v q n h)

include he in
theorem crest :
    (F.crest o i true).form W (w,q) = polarity R.turn.2 w *
      polarity R.turn.2 (F.topWord i Frame.unit.2) *
        (F.crest o j true).form W (v,R.sphere q) := by
  rw [Frame.crest,Frame.crest]
  refine Tally.count _ _ ?_ ?_ _ ?_
  · exact fun n => Weight.trim_eq (H.ample.crown_price H.fit w q i n)
  · exact fun n => Weight.trim_eq (H.ample.crown_price H.fit v (R.sphere q) j n)
  intro n
  rw [← crown_sign F R.turn i w q n,← polarity_join]
  exact H.value R (hw.crown H.fit H.placement i n) (hv.crown H.fit H.placement j n)
    (by rw [nodes_join,nodes_join,image_union,he,crown_move R w v q n h])

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
