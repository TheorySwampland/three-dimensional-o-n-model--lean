module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Two finite orthogonal reflections generate every sufficiently
small spatial displacement. No limiting plane reflection is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}

def pivot (t : ℝ) := (2+t)/(1+2*t)

theorem pivot_pos (ht : 0 < 1+2*t) (h : t < 1) : 1 < pivot t := by
  rw [pivot,lt_div_iff₀ ht]
  linarith only [h]

theorem pivot_sq (ht : 0 < 1+2*t) :
    pivot t ^ 2 - 1 = 3*(1-t^2)/(1+2*t)^2 := by
  rw [pivot]
  field_simp
  ring

theorem double (ht : 0 < 1+2*t) (hh : 0 < 1-t^2) (i : Fin 3) (z : Coord) :
    reflectAt i (pivot t) (reflectAt i 2 z) = cell i 1 t z := by
  let p := z.p i
  let d := amount i 2 z
  let e := amount i (pivot t) (reflectAt i 2 z)
  have h₀ : d = (z.sq+z.unit-4*p)/3 := by
    dsimp only [d,p,amount]
    norm_num
  have he : e = (z.sq+z.unit+2*d-2*pivot t*(p+2*d))/(pivot t^2-1) := by
    dsimp only [e,amount,reflectAt,d,p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [component,ite_eq_left rfl,mul_one]
    ring
  have h₁ : d+e = (t^2*(z.unit+z.sq)+2*t*p)/(1-t^2) := by
    rw [he,h₀,pivot_sq ht,pivot]
    field_simp
    ring
  have h₂ : 2*d+pivot t*e = (t*z.unit+t*z.sq+2*t^2*p)/(1-t^2) := by
    rw [he,h₀,pivot_sq ht,pivot]
    field_simp
    ring
  refine Coord.ext ?_ ?_ ?_
  · change z.unit + d + e = (z.unit+2*1*t*p+t^2*z.sq)/(1-1*t^2)
    rw [add_assoc,h₁,one_mul]
    field_simp
    ring
  · change z.sq + d + e = (z.sq+2*t*p+t^2*z.unit)/(1-1*t^2)
    rw [add_assoc,h₁,one_mul]
    field_simp
    ring
  change z.p + (2*d) • axis i + (pivot t*e) • axis i =
    z.p + ((t*z.unit+1*t*z.sq+2*1*t^2*p)/(1-1*t^2)) • axis i
  rw [add_assoc,← add_smul,h₂,one_mul,mul_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
