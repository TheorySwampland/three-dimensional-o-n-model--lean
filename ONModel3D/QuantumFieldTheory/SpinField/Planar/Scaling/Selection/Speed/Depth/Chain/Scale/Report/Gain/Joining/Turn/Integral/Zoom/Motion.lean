module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map

/-! Conjugation by a positive dilation scales the translational part of an isometry and keeps its colour action. -/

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

def motion (R : Rigid) (a : Spacing) : Rigid := ⟨R.turn,a.val • R.offset⟩

theorem move_point (R : Rigid) (a : Spacing) (x : Point 2) :
    (motion R a).point (a.val • x) = a.val • R.point x := by
  rw [Rigid.point,Rigid.point,map_smul,smul_add]
  rfl

theorem move_ball (R : Rigid) (a : Spacing) (q : Flow.Sphere) :
    (motion R a).sphere (ball a q) = ball a (R.sphere q) :=
  Prod.ext (move_point R a q.1) rfl

theorem move_item (R : Rigid) (a : Spacing) (i : Item) :
    (motion R a).item (i.scale a) = (R.item i).scale a := by
  cases i <;> simp only [Rigid.item,motion,Cube.item,Item.scale,
    Letter.Period.Magnetic.Placement.shift,Sum.map_inl,Sum.map_inr,map_smul,smul_add]

theorem move_nodes (R : Rigid) (a : Spacing) (he : (nodes w).image R.item = nodes v) :
    (nodes (shrinkBy a w)).image (motion R a).item = nodes (shrinkBy a v) := by
  rw [Mark.Tree.nodes_scale,Mark.Tree.nodes_scale,← he,image_image,image_image]
  exact congrArg (fun f => (nodes w).image f) (funext (move_item R a))

theorem move_sign (g : Group3) (a : Spacing) (w : Flow.Family) :
    polarity g.2 (shrinkBy a w) = polarity g.2 w := by
  refine prod_congr rfl fun i _ => ?_
  change (if ((w.2 i).scale a).marks = 0 then g.2.sign ((w.2 i).scale a).pin.2.2 else 1) =
    if (w.2 i).marks = 0 then g.2.sign (w.2 i).pin.2.2 else 1
  cases w.2 i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
