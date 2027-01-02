module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Pair

/-! Signed covariance of the actual solved density on every finite admissible diagram, including translations and arbitrary reorderings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Room (tag SoundAt Proper)
open Acceleration.Start
open Transfer (Values)
open Transfer.RealArc (atoms dual)
open scoped Classical
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {V W : Values} {o : F.Tables} {d : ℕ}

open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Calibration.Parent.Seed
variable (s : F.Solvable ι T d o V)
    (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T F.bound)
    (hi : Place.Invariant F W) (ht : Cube.Preserves F W)
    (hs : Physical.Sums (atoms s) rfl W)
    (hD : Kernel.PairInvariant F ((dual s).form W))
    (hd : ∀ z, Turn.Column.uniform F (Physical.column (atoms s) W z))

include hp hf ha hi ht hs hD hd

set_option maxHeartbeats 1000000 in
theorem density (R : Rigid) (hw : Proper F w) (hv : Proper F v)
    (he : (nodes w).image R.item = nodes v) {y : Point 2} (hy : Room.Avoids F T w y)
    (j : Fin d) :
    s.density.form W (w,F.around T.fine w y,j) =
      polarity R.turn.2 w * s.density.form W (v,F.around T.fine v (R.point y),j) := by
  have hz := R.avoids T he hy
  have hw' := ha.around hf hp hw hy
  have hv' := ha.around hf hp hv hz
  have ew := ha.margins.entry hf hw.legal hy
  have ev := ha.margins.entry hf hv.legal hz
  rw [Zoom.form s hs hw' j,Zoom.form s hs hv' j]
  rw [R.around F T.fine he] at hv' ev ⊢
  exact Zoom.link hp hf ha hi ht R (hd _) (hD R.turn) hw' hv' ew ev he (Zoom.light s W)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral
end
