module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Shift

/-! A single enclosing quarter test reads an off-centre chart by the ordinary affine pullback. The equality holds on all magnetic modes without a regularity condition on the vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

open Plane.Vertex (unit affine preserving place realize)
open Rigid.Special.Interior (shift shift_ball)
open Annulus.Symmetry.Physical.Translation (radius_le exists_extension dense test_pair)
open Stress.Insertion.Radial (Eigen Lowest)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {m : ℝ} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {x : Point 2} {l : Spacing}

theorem bound (w : ℂ) : radius (planeLift w) = ‖w‖ :=
  (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
    (Disk.plane_radius _)

theorem margin (hw : l.val + ‖w‖ ≤ 1) :
    l.val + radius (planeLift w) ≤ 1 := by rw [bound]; exact hw

theorem exterior (d : Scalar.Law Q c Δ) (hw : l.val + ‖w‖ ≤ 1) (ha : Far a) :
    Far (near d w l.property a) := by
  refine (Port.far d w l.property).mpr fun y hy => ?_
  have he : 1 < radius y := by
    have hu : 1 < radius (y-0) := Channel.remote false ha hy
    rwa [sub_zero] at hu
  have hm : radius y ≤ radius (y-planeLift w) + radius (planeLift w) :=
    Stress.Insertion.Wick.radius_comp y (planeLift w)
  exact lt_of_add_lt_add_right ((margin hw).trans_lt (he.trans_le hm))

theorem exterior_read (d : Scalar.Law Q c Δ) (hw : l.val + ‖w‖ ≤ 1) (ha : Far a) (u : E) :
    ⟪translate s h (margin hw) u,output s false ha⟫_ℝ =
      ⟪u,output s false (exterior d hw ha)⟫_ℝ := by
  change ⟪Radial.inward s 0 unit (insert s h (margin hw) u),
    Radial.outward s 0 unit (Channel.exterior s false ha)⟫_ℝ = _
  rw [← Radial.pairing,
    ← Port.placed_read s d false (exterior d hw ha),← chart_outer s _ _ h u]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
