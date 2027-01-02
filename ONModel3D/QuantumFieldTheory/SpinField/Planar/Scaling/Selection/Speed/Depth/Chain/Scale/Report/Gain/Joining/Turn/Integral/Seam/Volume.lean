module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Region

/-! Evaluate the integral on the opposite face with the same ordinary density and both original cutoffs. -/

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

open Motor (capped opposite measurable_capped measurableSet_opposite)
open MeasureTheory

def volume (M : Motor F T d o) (i : Fin F.ends.count) :=
  F.denseAt M.density M.density_weight T.fine (capped F true i) (measurable_capped true i)
    (opposite F T true i) (measurableSet_opposite true i)
    (fun _ => 1) measurable_const (fun _ => one_pos) F.hulled

theorem Covariance.volume_eq (H : Covariance M W) (R : Rigid)
    (hw : Room.Pane F true w q) (hv : Room.Pane F true v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) (k : Fin d) :
    (volume M i).form W ((w,q),k) = polarity R.turn.2 w *
      polarity R.turn.2 (F.topWord i Frame.unit.2) *
        (volume M j).form W ((v,R.sphere q),k) := by
  rw [← cap_sign R F i w q]
  refine transfer M.density M.density_weight
    (capped F true i) (measurable_capped true i) (opposite F T true i)
    (measurableSet_opposite true i) (fun p : Hulled => pad p.1 p.2) measurable_pad
    (capped F true j) (measurable_capped true j) (opposite F T true j)
    (measurableSet_opposite true j) (fun p : Hulled => pad p.1 p.2) measurable_pad
    (a := (w,q)) (b := (v,R.sphere q)) k R (cap R h he q)
    (H.ample.opposite_region H.fit H.placement hw i)
    (H.ample.opposite_region H.fit H.placement hv j)
    (region R H.fit T w v q h) (fun _ hy => hw.avoids H.ample.margins H.fit hy) ?_ H.density
  intro h₁ h₂
  have h₀ {s : Flow.Family} {l : Fin F.ends.count} {q : Flow.Sphere}
      (hu : (capped F true l (s,q)).1 = 0) : s.1 = 0 := by
    change s.1 + (Motor.word F true l).size = 0 at hu
    omega
  exact pad_empty F (h₀ h₁) (h₀ h₂) q (R.sphere q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
