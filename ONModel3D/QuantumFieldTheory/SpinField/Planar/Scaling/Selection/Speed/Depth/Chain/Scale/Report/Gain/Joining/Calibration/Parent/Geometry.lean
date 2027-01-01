module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Sites
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Center

/-! The contraction to the physical lattice and the dilation used
by the gap argument put each node at identical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (tile)
open Initial.Place (act)

open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {u r δ : ℝ} {m : ℕ}
    (l : Length F u r δ) (z : Site) (i : Grid m)

theorem scale_shift (a : Spacing) (b : Point 2) (x : Item) :
    Item.scale a (Placement.shift b x) = Placement.shift (a.val • b) (Item.scale a x) := by
  cases x <;> simp only [Placement.shift,Item.scale,Sum.map_inl,Sum.map_inr,smul_add]

theorem shift_shift (a b : Point 2) (x : Item) :
    Placement.shift a (Placement.shift b x) = Placement.shift (b+a) x := by
  cases x <;> simp only [Placement.shift,Sum.map_inl,Sum.map_inr,add_assoc]

def position (F : Frame κ) (r : ℝ) (z : Site) (m : ℕ) : Item → Item :=
  act (-(r • embed z),tile F m 0)

theorem child_center :
    (tile F m 0).val • (r • embed (address z i)) + -(r • embed z) =
      r • Report.center i := by
  rw [Report.tile_zero,← sub_eq_add_neg]
  exact Cluster.fine_child m r z i

theorem idle_position (x : Item) :
    position F r z m (act (r • embed (address z i),l.down.factor) x) =
      Item.scale l.down.factor (act (Report.center i,tile F m 0) x) := by
  have hr : l.down.factor.val = r := l.spacing.symm
  have he : tile F m 0 * l.down.factor = l.down.factor * tile F m 0 :=
    Subtype.ext (mul_comm _ _)
  simp only [position,act,scale_shift,shift_shift,Mark.scale_item,he,hr,child_center]

theorem active_position (x : Item) :
    position F r z m x =
      Item.scale l.down.factor (act (Report.center i,tile F m 1)
        (Item.scale l.up.factor (Placement.shift (-(r • embed (address z i))) x))) := by
  have hr : l.down.factor.val = r := l.spacing.symm
  have ht : l.down.factor * tile F m 1 * l.up.factor = tile F m 0 := by
    apply Subtype.ext
    rw [spacing_mul,spacing_mul,hr]
    exact l.first m
  have hz : (tile F m 0).val • (-(r • embed (address z i))) + r • Report.center i =
      -(r • embed z) := by
    rw [smul_neg,← child_center,neg_add_cancel_left]
  simp only [position,act]
  rw [scale_shift,Mark.scale_item,Mark.scale_item,ht,scale_shift,shift_shift,hr,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
