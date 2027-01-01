module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Law

/-! In the reflected charts a single signed permutation acts at
every magnetic leg, with the spin colour fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Calibration.Symmetry.Cube (Spatial spatial rotate)
open Recovery.Letter.Restart.Symmetry (point_linear)
open scoped Classical

namespace Reflection

def axis : Spatial := ⟨1,fun i => decide (i = 0)⟩

theorem axis_apply (x : Point 2) : point_linear axis x = Atlas.reflect x := by
  funext i
  change (if decide (i = 0) then -x i else x i) = _
  simp [Atlas.reflect]

theorem change (z w : Atlas.Space) (x : Point 2) :
    Atlas.change (Atlas.flip z) (Atlas.flip w) (Atlas.reflect x) =
      Atlas.reflect (Atlas.change z w x) := by
  rw [Atlas.change,Atlas.Resolution.chart_mirror,Atlas.flip_coord]
  rfl

theorem ratio (z w : Atlas.Space) (x : Point 2) :
    scale (Atlas.flip z) (Atlas.flip w) (Atlas.reflect x) = scale z w x := by
  apply Subtype.ext
  simp only [scale,change,Atlas.Resolution.unit_mirror]

theorem turn_item (x : Item) :
    Calibration.Symmetry.Cube.item (axis,1) x = Graph.mirrorItem x := by
  cases x <;> simp only [Calibration.Symmetry.Cube.item,Sum.map_inl,Sum.map_inr,axis_apply,
    Graph.mirrorItem]
  rfl

theorem placed (z w : Atlas.Space) (x : Item) :
    item (Atlas.flip z) (Atlas.flip w) (Graph.mirrorItem x) =
      Graph.mirrorItem (item z w x) := by
  cases x <;> simp only [item,Graph.mirrorItem,leg,change,ratio]

theorem lifted (z w : Atlas.Space) (y : Space ℝ) :
    spatial axis (lift ℝ z w y) =
      lift ℝ (Atlas.flip z) (Atlas.flip w) (spatial axis y) := by
  refine token_ext (U := (spatial axis).comp (lift ℝ z w))
    (V := (lift ℝ (Atlas.flip z) (Atlas.flip w)).comp (spatial axis)) ?_ y
  intro x
  rw [AlgHom.comp_apply,AlgHom.comp_apply,lift_token,Calibration.Symmetry.Cube.spatial_token,
    Calibration.Symmetry.Cube.spatial_token,lift_token,axis_apply,axis_apply]
  simp only [leg,change,ratio]

theorem leg (x : Item) :
    spatial axis (token ℝ x.pin) = token ℝ (Graph.mirrorItem x).pin := by
  rw [Calibration.Symmetry.Cube.spatial_token,axis_apply]
  cases x <;> rfl

theorem seat (x : Item) : (Graph.mirrorItem x).seat = rotate axis x.seat := by
  rw [Calibration.Symmetry.Cube.rotate,axis_apply]
  cases x <;> rfl

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
