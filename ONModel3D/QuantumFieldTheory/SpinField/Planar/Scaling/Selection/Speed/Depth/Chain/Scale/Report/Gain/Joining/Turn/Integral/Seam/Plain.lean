module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Enumerate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Units

/-! Read every magnetic root exactly once in an ordinary word without marks. -/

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

open Shield.Frontier.Letter.Activation.Route.Trace.Component (points)
open Mark.Tree (mem_nodes)
open Joint.Density (pointEquiv point_tip touches_form)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem plain_count (hw : Plain w) : pointCount w = w.1 := by
  rw [pointCount,Room.sift_card]
  unfold Plain at hw
  simp [hw]

theorem touches (M : Motor F T d o) (W : Flow.Family → ℝ)
    (ha : Room.Ample F T F.bound) (hf : Fit F)
    (hw : Room.Proper F w) (h : Plain w) (q : Flow.Sphere) (k : Fin d) :
    M.touches.form W ((w,q),k) = ∑ i, M.touch.form W (Flow.root w (w.2 i),k) := by
  rw [touches_form M ha hf (w,q) hw k W]
  symm
  refine Fintype.sum_equiv (pointEquiv w h) _ _ fun i => ?_
  rw [point_tip w h i]

theorem Covariance.plain (H : Covariance M W) (R : Rigid) (hw : Room.Proper F w)
    (hv : Room.Proper F v) (h : Plain w) (h' : Plain v)
    (he : (nodes w).image R.item = nodes v) (q : Flow.Sphere) (k : Fin d) :
    M.touches.form W ((w,q),k) = polarity R.turn.2 w *
      M.touches.form W ((v,R.sphere q),k) := by
  obtain ⟨e,hg⟩ := enumerate R H.fit hw.legal hv.legal he
  rw [touches M W H.ample H.fit hw h,touches M W H.ample H.fit hv h',mul_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [← hg i]
  have hi : w.2 i ∈ points w := mem_filter.mpr ⟨mem_nodes.mpr ⟨i,rfl⟩,h i⟩
  exact H.root R hw hv he hi k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
