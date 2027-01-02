module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Raw

/-! Apply isometric covariance after one common period dilation and return to the two unscaled diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)

open Acceleration.Start
open Transfer (Values)
open Shield.Frontier.Letter.Activation.Route.Trace.Component

set_option maxHeartbeats 800000 in
theorem link {W : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}
    (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T K)
    (hi : Place.Invariant F W) (ht : Cube.Preserves F W)
    (R : Rigid) (hd : Turn.Column.uniform F d) (hD : Rigid.Fixed F D R.turn)
    (hw : Room.SoundAt F T K (w,q)) (hv : Room.SoundAt F T K (v,R.sphere q))
    (ew : Room.Entry F.protect F.ratio.val q (F.finer T.finer) w)
    (ev : Room.Entry F.protect F.ratio.val (R.sphere q) (F.finer T.finer) v)
    (he : (nodes w).image R.item = nodes v) (L : Table.Map ℕ) :
    Transfer.localValue F T W W d D L w q =
      polarity R.turn.2 w * Transfer.localValue F T W W d D L v (R.sphere q) := by
  obtain ⟨n,hn,hm⟩ := ((site hp hf ha hw ew).and (site hp hf ha hv ev)).exists
  have h₀ : Intrinsic.Aligned F F := ⟨rfl,rfl,rfl⟩
  have h₁ : Rigid.Covariant (motion R (F.finer n)) F 1 0 {0} {0} W W :=
    Rigid.raw_turn h₀ hi ht
  have h₂ : Contact.Setup F T 1 := ⟨⟨K,ha⟩,hf,hp,le_rfl⟩
  rw [value hi (finer_power F n) d D L hw,value hi (finer_power F n) d D L hv,
    ← move_ball]
  rw [← move_ball] at hm
  rw [← move_sign R.turn (F.finer n) w]
  exact Rigid.local_link h₂ h₁ h₁ (move_nodes R _ he) hd hD L hn hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
