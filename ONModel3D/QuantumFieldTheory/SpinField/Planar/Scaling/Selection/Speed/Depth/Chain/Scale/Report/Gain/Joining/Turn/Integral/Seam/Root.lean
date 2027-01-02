module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root

/-! The physical contact at a marked magnetic point transforms with the sign of the original diagram, regardless of its enumeration. -/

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

open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Room (socket)
open Mark.Tree (mem_nodes)

theorem Covariance.root (H : Covariance M W) (R : Rigid) (hw : Room.Proper F w)
    (hv : Room.Proper F v) (he : (nodes w).image R.item = nodes v)
    {a : Item} (h : a ∈ points w) (k : Fin d) :
    M.touch.form W (Flow.root w a,k) = polarity R.turn.2 w *
      M.touch.form W (Flow.root v (R.item a),k) := by
  have hh : R.item a ∈ points v := by
    rw [← R.points_image he]
    exact mem_image.mpr ⟨_,h,rfl⟩
  have clear {z : Flow.Family} {x : Item} (hz : Room.Proper F z) (hx : x ∈ points z) :
      Room.ClearAt F (sift Differs x z) (socket x) := by
    obtain ⟨hm,hm'⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := mem_nodes.mp hm
    exact hz.root H.fit hm'
  have hn : (nodes (sift Differs a w)).image R.item = nodes (sift Differs (R.item a) v) := by
    rw [← R.node_image,← R.sift_root,sift_nodes,sift_nodes,R.node_image,he]
  have hc := clear hv hh
  rw [R.socket_image] at hc
  have ht := H.touch R (clear hw h) hc hn a.color k
  rw [Rigid.sign_tail R.turn H.fit hw.legal h,← R.color (mem_filter.mp h).2,← R.socket_image] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
