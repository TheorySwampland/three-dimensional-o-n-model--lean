module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Point

/-! Compute the actual clearance after a displacement, signed coordinate action or arbitrary reordering of the rotated family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Shield.Frontier.Letter.Activation.Route.Trace.Component

theorem free_radius (w : Flow.Family) (y : Point 2) :
    clearance (R.family w) (R.point y) = clearance w y := by
  refine iInf_congr fun i => ?_
  change max (QFTInfra.Foundation.radius (R.point y - (R.item (w.2 i)).center))
    (R.item (w.2 i)).first = _
  rw [R.center,R.first,R.gap]

theorem around (F : Frame κ) (n : ℕ) (he : (nodes w).image R.item = nodes v)
    (y : Point 2) :
    F.around n v (R.point y) = R.sphere (F.around n w y) := by
  rw [← Intrinsic.around F n ((R.node_image w).trans he),Frame.around,
    R.free_radius]
  rfl

theorem avoids (T : Tuning κ) (he : (nodes w).image R.item = nodes v)
    {y : Point 2} (hw : Room.Avoids F T w y) :
    Room.Avoids F T v (R.point y) := by
  apply Intrinsic.avoids ((R.node_image w).trans he)
  intro j hj
  change (R.item (w.2 j)).marks = 0 at hj
  rw [R.marks] at hj
  change (R.item (w.2 j)).first ≤
    F.period^T.hollow * QFTInfra.Foundation.radius (R.point y - (R.item (w.2 j)).center)
  rw [R.first,R.center,R.gap]
  exact hw j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
