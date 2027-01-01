module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Picture

/-! The rotated picture is the union of the old nodes and the
rotated arm picture. Only the original low word contributes a new sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Critical (Spacing)
open Acceleration.Start.Local (tone added branch vacant)
open Letter.Period.Magnetic.Initial.Place (act)
open Letter.Period.Magnetic.Placement (place)
open Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join nodes_scale)
open Slot (scale shrinkBy)

theorem placed_sign (g : Group3) (x : Point 2) (a : Spacing) (w : Flow.Family) :
    polarity g.2 (place x a w) = polarity g.2 w := by
  refine prod_congr rfl fun j _ => ?_
  let c (i : Item) := if i.marks = 0 then g.2.sign i.pin.2.2 else 1
  change c (act (x,a) (w.2 j)) = c (w.2 j)
  cases w.2 j <;> rfl

theorem added_sign (g : Group3) (F : Frame κ) (i : Fin F.ends.count)
    (T b : ℝ) (n : ℕ) (w : Flow.Family) (z : Space) :
    polarity g.2 (added F i T b n w z) = polarity g.2 w * polarity g.2 (F.lowWord i) := by
  have hz : polarity g.2 (Cube.old F n) = 1 := by
    refine prod_eq_one fun j _ => ?_
    cases n with
    | zero => exact Fin.elim0 j
    | succ n => rfl
  rw [added,polarity_join,branch,placed_sign,Slot.arm,polarity_join,
    show Flow.ring (0,scale F n) n = Cube.old F n from rfl,hz,one_mul]
  refine congrArg _ (prod_congr rfl fun j _ => ?_)
  let c (a : Item) := if a.marks = 0 then g.2.sign a.pin.2.2 else 1
  change c (Item.scale _ ((F.lowWord i).2 j)) = c ((F.lowWord i).2 j)
  cases (F.lowWord i).2 j <;> rfl

theorem added_nodes (F : Frame κ) (i : Fin F.ends.count)
    (T b : ℝ) (n : ℕ) (w : Flow.Family) (z : Space) :
    nodes (added F i T b n w z) =
      nodes w ∪ picture F n z (tone F T b w z) (nodes (F.lowWord i)) := by
  rw [added,nodes_join,branch_picture]

theorem added_turn {w v : Flow.Family} (h : (nodes w).image (Cube.item g) = nodes v)
    (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (n : ℕ) (z : Space) :
    (nodes (added F i T b n w z)).image (Cube.item g) =
      nodes v ∪ picture F n (Cube.spin g.1 z) (tone F T b v (Cube.spin g.1 z))
        ((nodes (F.lowWord i)).image (Cube.item g)) := by
  rw [added_nodes,image_union,h,picture_turn,tone_eq h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
