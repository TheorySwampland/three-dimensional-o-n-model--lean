module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn

/-! The node relation and colour factor on the unit outer template persist at every radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {g : Group3}
    {i j : Fin F.ends.count} {a : Spacing} {n : ℕ}

theorem top_scale (F : Frame κ) (i : Fin F.ends.count) (a : Spacing) :
    F.topWord i a = Slot.shrinkBy a (F.topWord i unit.2) := by
  have h : Zoom.ball a unit = (0,a) :=
    Prod.ext (smul_zero a.val) (Subtype.ext (mul_one a.val))
  have e := Zoom.pattern a F.ends.unit (F.ends.outer i) unit
  rw [h] at e
  exact e

theorem top_nodes (a : Spacing)
    (he : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2)) :
    (nodes (F.topWord i a)).image (Cube.item g) = nodes (F.topWord j a) := by
  rw [top_scale F i a,top_scale F j a,Mark.Tree.nodes_scale,Mark.Tree.nodes_scale,← he,
    image_image,image_image]
  exact image_congr fun x _ => Inward.scale_turn g a x

theorem top_sign (g : Group3) (F : Frame κ) (i : Fin F.ends.count) (a : Spacing) :
    polarity g.2 (F.topWord i a) = polarity g.2 (F.topWord i unit.2) := by
  rw [top_scale F i a,Zoom.move_sign]

theorem ring_nodes (g : Group3) (a : Spacing) (n : ℕ) :
    (nodes (Flow.ring (0,a) n)).image (Cube.item g) = nodes (Flow.ring (0,a) n) := by
  have h : Cube.family g (Flow.ring (0,a) n) = Flow.ring (0,a) n := by
    cases n with
    | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
    | succ n =>
      exact Sigma.ext rfl (heq_of_eq (funext fun _ =>
        congrArg Sum.inr (Prod.ext (map_zero (point_linear g.1)) rfl)))
  rw [← Cube.nodes,h]

theorem ring_sign (g : Group3) (q : Flow.Sphere) (n : ℕ) :
    polarity g.2 (Flow.ring q n) = 1 := by
  refine prod_eq_one fun i _ => ?_
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint
end
