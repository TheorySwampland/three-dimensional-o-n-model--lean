module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Map
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Translations act triangularly on the homogeneous coordinates.
Affine recentering includes the inverse dilation. -/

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

def move (i : Fin 3) (t : ℝ) (z : Coord) : Coord :=
  ⟨z.unit,z.sq+2*t*z.p i+t^2*z.unit,z.p+(t*z.unit) • axis i⟩

theorem component (i j : Fin 3) : (axis (d := 2) i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem height_move (i : Fin 3) (t : ℝ) (x : Point 2) :
    Cayley.height (x + t • axis i) = Cayley.height x + 2*t*x i + t^2 := by
  fin_cases i <;> simp [Cayley.square,component] <;> ring

theorem move_at (i : Fin 3) (t : ℝ) (x : Point 2) (r : ℝ) :
    move i t (atScale x r) = atScale (x + t • axis i) r := by
  refine Coord.ext rfl ?_ ?_
  · simp only [move,atScale,height_move,Pi.smul_apply,smul_eq_mul]
    ring
  change r • x + (t*r) • axis i = r • (x + t • axis i)
  rw [smul_add,smul_smul,mul_comm]

theorem move_cancel (i : Fin 3) (t : ℝ) (z : Coord) :
    move i t (move i (-t) z) = z := by
  refine Coord.ext rfl ?_ ?_
  · simp only [move,Pi.add_apply,Pi.smul_apply,component,ite_eq_left,smul_eq_mul]
    ring
  change z.p + (-t*z.unit) • axis i + (t*z.unit) • axis i = _
  rw [neg_mul,neg_smul,add_assoc,neg_add_cancel,add_zero]

def localize (i : Fin 3) (t a : ℝ) : Coord → Coord :=
  scale a ∘ move i (-t)

def place (i : Fin 3) (t a : ℝ) : Coord → Coord :=
  move i t ∘ scale a⁻¹

theorem localize_at (ha : 0 < a) (i : Fin 3) (t : ℝ) (x : Point 2) (r : ℝ) :
    localize i t a (atScale x r) = atScale (a⁻¹ • (x - t • axis i)) (r*a) := by
  rw [localize,Function.comp_apply,move_at,neg_smul,← sub_eq_add_neg,scale_at ha]

theorem place_at (ha : 0 < a) (i : Fin 3) (t : ℝ) (x : Point 2) (r : ℝ) :
    place i t a (atScale x r) = atScale (a • x + t • axis i) (r*a⁻¹) := by
  rw [place,Function.comp_apply,scale_at (inv_pos.mpr ha),inv_inv,move_at]

theorem place_cancel (ha : 0 < a) (i : Fin 3) (t : ℝ) (z : Coord) :
    place i t a (localize i t a z) = z := by
  have h := scale_cancel (inv_pos.mpr ha) (move i (-t) z)
  rw [inv_inv] at h
  simp only [place,localize,Function.comp_apply,h,move_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
