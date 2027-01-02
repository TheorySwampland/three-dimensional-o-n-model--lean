module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Swing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Wrapped
import Mathlib.Tactic.Ring

/-! Combine the actual far test and the two exterior readings on the same physical table. -/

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

include H hw hv he

theorem swings (k : Fin d) :
    (∑ i, M.far.form W (i,k) * (F.swing o i).form W (w,q)) =
      polarity R.turn.2 w * ∑ i, M.far.form W (i,k) * (F.swing o i).form W (v,R.sphere q) := by
  refine Rigid.weighted (fun i => M.far.form W (i,k)) (fun i => M.far.form W (i,k))
    (fun i => polarity R.turn.2 (F.topWord i Frame.unit.2))
    (fun i => (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn))
    (fun i => nodes (F.topWord i Frame.unit.2)) _
    (fun i => (F.swing o i).form W (w,q))
    (fun i => (F.swing o i).form W (v,R.sphere q))
    (fun _ => Cube.square _ _) (H.far R.turn k) ?_
    (fun _ _ h => H.swing_equal hv h) (fun _ _ h => H.swing R hw hv he h)
  intro i j h
  have hu := Rigid.unturn R.turn h
  exact congrArg₂ (· * ·)
    (Rigid.signs_eq R.turn H.fit ((H.fit.outer i).legal _) ((H.fit.outer j).legal _) hu)
    (H.swing_equal hw hu)

theorem away (k : Fin d) :
    M.away.form W ((w,q),k) = polarity R.turn.2 w * M.away.form W ((v,R.sphere q),k) := by
  rw [distant M W H.ample,distant M W H.ample,H.wrapped R hw hv he k,
    H.bare R hw hv k,H.value R hw.proper hv.proper he,H.swings R hw hv he k]
  ring

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
