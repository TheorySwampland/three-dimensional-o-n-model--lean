module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap

/-! Specialize a rigid comparison to the identity to identify duplicate representatives in a template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear_apply)
open Calibration.Symmetry
open Rigid (turning)
open scoped Classical

theorem still : (turning 1).item = id := by
  rw [Rigid.turned_item]
  exact funext Cube.item_one

theorem fixed (q : Flow.Sphere) : (turning 1).sphere q = q := by
  refine Prod.ext ?_ rfl
  change (turning 1).point q.1 = q.1
  rw [Rigid.turned_point,point_linear_apply,show (1 : Group3).1 = 1 from rfl,map_one]
  rfl

theorem fixed_nodes (v : Finset Item) : v.image (Cube.item 1) = v := by
  rw [show Cube.item 1 = id from funext Cube.item_one,Finset.image_id]

theorem sign_one (w : Flow.Family) : polarity (1 : Group3).2 w = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  split <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
