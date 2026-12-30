module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FieldSimp

/-! The conformal factor and the inversion of the half space induced
by reflection in a circle of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped Topology
open Stress.Geometry (interaction_radius radius_pos radius_smul)
open scoped ContDiff

variable (w : ℂ) {s : ℝ} (hs : 0 < s) {x : Point 2}

def factor (w : ℂ) (s : ℝ) (x : Point 2) : ℝ :=
  s^2 / radius (x - planeLift w)^2

def turn (w : ℂ) (s : ℝ) (x : Point 2) : Point 2 :=
  factor w s x • (x - planeLift w) + planeLift w

theorem off_centre (hx : x ∈ future) : x - planeLift w ≠ 0 := by
  intro he
  have h := congrFun (sub_eq_zero.mp he) 0
  exact (show 0 < x 0 from hx).ne' h

theorem centre_pos (hx : x ∈ future) : 0 < radius (x - planeLift w) :=
  radius_pos (off_centre w hx)

include hs in
theorem factor_pos (hx : x ∈ future) : 0 < factor w s x :=
  div_pos (sq_pos_of_pos hs) (sq_pos_of_pos (centre_pos w hx))

theorem factor_smooth (s : ℝ) : ContDiffOn ℝ ∞ (factor w s) future := by
  have hd : ContDiff ℝ ∞ (fun x : Point 2 => radius (x - planeLift w)^2) :=
    Sphere.smooth_radius.comp (contDiff_id.sub contDiff_const)
  exact contDiffOn_const.div hd.contDiffOn fun _ hx => (sq_pos_of_pos (centre_pos w hx)).ne'

theorem turn_smooth (s : ℝ) : ContDiffOn ℝ ∞ (turn w s) future :=
  ((factor_smooth w s).smul (contDiffOn_id.sub contDiffOn_const)).add contDiffOn_const

include hs

theorem turn_future (hx : x ∈ future) : turn w s x ∈ future := by
  change 0 < factor w s x * (x 0 - 0) + 0
  rw [sub_zero,add_zero]
  exact mul_pos (factor_pos w hs hx) hx

theorem turn_radius (hx : x ∈ future) :
    radius (turn w s x - planeLift w) = s^2 / radius (x - planeLift w) := by
  rw [turn,add_sub_cancel_right,interaction_radius,radius_smul (factor_pos w hs hx).le,
    ← interaction_radius,factor]
  field_simp [(centre_pos w hx).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
