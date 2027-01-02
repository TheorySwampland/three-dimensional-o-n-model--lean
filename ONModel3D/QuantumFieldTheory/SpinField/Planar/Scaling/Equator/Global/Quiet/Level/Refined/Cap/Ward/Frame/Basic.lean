module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The homogeneous actions of resizing and unit Kelvin inversion on
the normalized scalar source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

open Planar.Recovery.Plane (future)

def scale (a : ℝ) (z : Coord) : Coord := ⟨a*z.unit,a⁻¹*z.sq,z.p⟩

def invert (z : Coord) : Coord := ⟨z.sq,z.unit,z.p⟩

theorem scale_at (ha : 0 < a) (x : Point 2) (r : ℝ) :
    scale a (atScale x r) = atScale (a⁻¹ • x) (r*a) := by
  refine Coord.ext ?_ ?_ ?_
  · exact mul_comm a r
  · change a⁻¹ * (r*Cayley.height x) = r*a*Cayley.height (a⁻¹ • x)
    rw [Cayley.scaled]
    field_simp
  change r • x = (r*a) • a⁻¹ • x
  rw [smul_smul,mul_inv_cancel_right₀ ha.ne']

theorem resize (d : Scalar.Law Q c Δ) (ha : 0 < a) (f : Test Q c) :
    Push Δ f (f.resize d.scales ha) (scale a) := by
  refine changes fun x _ => ⟨_,a,ha,scale_at ha x,?_⟩
  rw [Cayley.resize_value d,smul_inv_smul₀ ha.ne']

theorem invert_at (hx : x ∈ future) (r : ℝ) :
    invert (atScale x r) = atScale (Disk.turn 0 1 x) (r*Cayley.height x) := by
  have hp := Cayley.height_pos hx
  rw [Cayley.inverse]
  refine Coord.ext rfl ?_ ?_
  · change r = r*Cayley.height x*Cayley.height ((Cayley.height x)⁻¹ • x)
    rw [Cayley.scaled]
    field_simp
  change r • x = (r*Cayley.height x) • (Cayley.height x)⁻¹ • x
  rw [smul_smul,mul_inv_cancel_right₀ hp.ne']

theorem inverse (d : Scalar.Law Q c Δ) (f : Test Q c) :
    Push Δ f (Cayley.radial d f) invert := by
  refine changes fun x hx => ?_
  have hu : x ∈ future := f.upper x (subset_closure hx)
  have hp := Cayley.height_pos hu
  refine ⟨_,_,hp,invert_at hu,?_⟩
  have he : Cayley.height (Disk.turn 0 1 x) = (Cayley.height x)⁻¹ := by
    rw [Cayley.inverse,Cayley.scaled]
    field_simp
  rw [Cayley.radial_value,he,inv_inv,Cayley.inverse (Disk.turn 0 1 x),he,inv_inv,
    Cayley.inverse,smul_inv_smul₀ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
