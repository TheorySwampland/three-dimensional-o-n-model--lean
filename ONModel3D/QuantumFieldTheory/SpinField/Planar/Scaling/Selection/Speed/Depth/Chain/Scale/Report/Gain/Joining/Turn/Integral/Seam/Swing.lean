module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Crest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term

/-! Retain the disconnected subtraction in the response from an outer template. -/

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

open MeasureTheory
variable (H : Covariance M W)

include H

theorem swing_form (i : Fin F.ends.count) (w : Flow.Family) (q : Flow.Sphere) :
    (F.swing o i).form W (w,q) = (F.crest o i true).form W (w,q) +
      -1 * (W w * (F.crest o i false).form W (w,q)) := by
  let X := (F.read o (Prod.fst : Hulled → Flow.Family) measurable_fst).weigh
    (F.crest o i false) rfl
  rw [Frame.swing,Symbol.sum]
  dsimp only
  rw [Fintype.sum_bool]
  exact congrArg ((F.crest o i true).form W (w,q) + ·)
    (Joint.Density.paid W X F.hulled (fun _ => -1) measurable_const (w,q)
      (H.ample.drop w q (show |(-1:ℝ)| ≤ 1 by rw [abs_neg,abs_one])))

theorem swing (R : Rigid) (hw : Room.Enclosure F w q) (hv : Room.Enclosure F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) :
    (F.swing o i).form W (w,q) = polarity R.turn.2 w *
      polarity R.turn.2 (F.topWord i Frame.unit.2) * (F.swing o j).form W (v,R.sphere q) := by
  rw [H.swing_form,H.swing_form,H.crest R hw hv he h,H.bare_crest R hw hv h,
    H.value R hw.proper hv.proper he,mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  ac_rfl

theorem swing_equal (hw : Room.Enclosure F w q)
    (h : nodes (F.topWord i Frame.unit.2) = nodes (F.topWord j Frame.unit.2)) :
    (F.swing o i).form W (w,q) = (F.swing o j).form W (w,q) := by
  have hh := H.swing (Rigid.turning 1) hw (v := w) (by rw [fixed]; exact hw)
    (by rw [still,image_id]) ((fixed_nodes _).trans h)
  rw [fixed,show (Rigid.turning 1).turn = 1 from rfl,sign_one,sign_one,one_mul,one_mul] at hh
  exact hh

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
