module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Translation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The homogeneous fractional transformation in one coordinate.
The two signs describe circular time and hyperbolic spatial
motion, respectively. -/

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

def cell (i : Fin 3) (σ t : ℝ) (z : Coord) : Coord :=
  ⟨(z.unit+2*σ*t*z.p i+t^2*z.sq)/(1-σ*t^2),
   (z.sq+2*t*z.p i+t^2*z.unit)/(1-σ*t^2),
   z.p+((t*z.unit+σ*t*z.sq+2*σ*t^2*z.p i)/(1-σ*t^2)) • axis i⟩

theorem cell_zero (i : Fin 3) (σ : ℝ) (z : Coord) : cell i σ 0 z = z := by
  simp [cell]

theorem multiply (r a : ℝ) (z : Coord) : scale r (scale a z) = scale (r*a) z := by
  simp only [scale,mul_assoc,mul_inv]

theorem exchange (t : ℝ) (z : Coord) : invert (scale t z) = scale t⁻¹ (invert z) := by
  simp only [scale,invert,inv_inv]

theorem slide (i : Fin 3) (t a : ℝ) (ha : a ≠ 0) (z : Coord) :
    move i t (scale a z) = scale a (move i (a*t) z) := by
  refine Coord.ext rfl ?_ ?_
  · simp only [move,scale]
    field_simp
  change z.p+(t*(a*z.unit)) • axis i = z.p+(a*t*z.unit) • axis i
  rw [← mul_assoc,mul_comm t]

theorem reflect (hs : σ^2 = 1) (i : Fin 3) (t : ℝ) (z : Coord) :
    invert (cell i σ t z) = cell i σ (σ*t) (invert z) := by
  simp only [cell,invert,mul_pow,hs,one_mul,← mul_assoc]
  rw [show 2*σ*σ = 2 by rw [mul_assoc,← sq,hs,mul_one],
    show σ*σ = 1 by rw [← sq,hs]]
  rw [one_mul,add_comm (σ*t*z.sq)]

theorem factor (hs : σ^2 = 1) (ht : 1-σ*t^2 ≠ 0) (i : Fin 3) (z : Coord) :
    cell i σ t z =
      move i t (scale (1-σ*t^2)⁻¹ (invert (move i (σ*t) (invert z)))) := by
  refine Coord.ext ?_ ?_ ?_
  · simp only [cell,move,scale,invert,mul_pow,hs,one_mul]
    ring
  · simp only [cell,move,scale,invert,mul_pow,hs,one_mul,inv_inv,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,component,ite_eq_left]
    linear_combination
      (2*t*z.p i+(1+σ*t^2)*z.sq) * (mul_inv_cancel₀ ht) +
      ((1-σ*t^2)⁻¹*t^4*z.sq) * hs
  simp only [cell,move,scale,invert,mul_pow,hs,one_mul,add_assoc,← add_smul]
  congr 2
  linear_combination
    (σ*t*z.sq) * (mul_inv_cancel₀ ht) + ((1-σ*t^2)⁻¹*t^3*z.sq) * hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
