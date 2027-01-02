module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Window

/-! Compare all marked tips on the moved outer template in one finite sum. -/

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

open Motor (capped word tip)
open Shield.Frontier.Letter.Activation.Route.Trace.Component (points)
open Mark.Tree (mem_nodes)

theorem Covariance.endpoints (H : Covariance M W) (R : Rigid)
    (hw : Room.Pane F true w q) (hv : Room.Pane F true v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) (k : Fin d) :
    (∑ a, M.touch.form W (Flow.root (capped F true i (w,q)) (tip F true i a (w,q)),k)) =
      polarity R.turn.2 w * polarity R.turn.2 (F.topWord i Frame.unit.2) *
        ∑ a, M.touch.form W (Flow.root (capped F true j (v,R.sphere q))
          (tip F true j a (v,R.sphere q)),k) := by
  obtain ⟨e,hg⟩ := positions R h H.fit w v q
  rw [← cap_sign R F i w q,mul_sum]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have ha : tip F true i a (w,q) ∈ points (capped F true i (w,q)) :=
    mem_filter.mpr ⟨mem_nodes.mpr (Room.tip_index F true i a w q),rfl⟩
  rw [← hg a]
  exact H.root R (hw.close H.fit H.placement i) (hv.close H.fit H.placement j)
    (cap R h he q) ha k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
