module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Mirror
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spatial reflection across the half-space boundary corresponds
to radial inversion in the disk chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Collision.Mirror (point_apply)

variable {x : Point 2}

def flip (x : Point 2) : Point 2 := ![x 0,x 1,-x 2]

theorem flip_zero (x : Point 2) : flip x 0 = x 0 := rfl

theorem flip_one (x : Point 2) : flip x 1 = x 1 := rfl

theorem flip_two (x : Point 2) : flip x 2 = -x 2 := rfl

theorem flip_upper : flip x ∈ future ↔ x ∈ future := by
  change 0 < flip x 0 ↔ 0 < x 0
  rw [flip_zero]

theorem height_flip (x : Point 2) : height (flip x) = height x := by
  rw [square,square,flip_zero,flip_one,flip_two,neg_sq]

theorem origin : planeLift 0 = 0 := by
  ext i
  fin_cases i <;> simp [planeLift]

theorem factor (x : Point 2) : Disk.factor 0 1 x = (height x)⁻¹ := by
  rw [Disk.factor,origin,sub_zero,one_pow,one_div]
  rfl

theorem inverse (x : Point 2) : Disk.turn 0 1 x = (height x)⁻¹ • x := by
  rw [Disk.turn,factor,origin,sub_zero,add_zero]

theorem height_pos (hx : x ∈ future) : 0 < height x := by
  have h := Disk.centre_pos 0 hx
  rw [origin,sub_zero] at h
  exact sq_pos_of_pos h

theorem flip_weight (hx : x ∈ future) :
    weight (flip x) = weight x * (height (point x))⁻¹ := by
  have he : height x + 2*(-x 2) + 1 = (height x + 2*x 2 + 1) * height (point x) := by
    rw [image hx]
    linarith only [congrArg (· * (2*x 2)) (normalized hx)]
  rw [weight_eq,weight_eq,height_flip,flip_two,he,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_assoc]

theorem flip_point (hx : x ∈ future) :
    point (flip x) = Disk.turn 0 1 (point x) := by
  rw [inverse]
  have hv := inv_mul_cancel₀ (height_pos (upper hx)).ne'
  rw [image hx] at hv
  ext i
  fin_cases i
  · change point (flip x) 0 = (height (point x))⁻¹ * point x 0
    rw [zero,zero,flip_zero,flip_weight hx]
    ring
  · change point (flip x) 1 = (height (point x))⁻¹ * point x 1
    rw [one,one,flip_one,flip_weight hx]
    ring
  change point (flip x) 2 = (height (point x))⁻¹ * point x 2
  rw [two,two,flip_two,flip_weight hx,image hx]
  linarith only [hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
