module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of support changes the pole and its offset by affine terms.
The error in the equation at a marker is proportional to its height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart)
open scoped RealInnerProductSpace

variable {g : Chart} {r o b c : ℝ} {z : ℂ}

def hub (o : ℝ) (g : Chart) (r b : ℝ) := pole o (axis g r b) (size g r b)

def level (o : ℝ) (g : Chart) (r b : ℝ) := offset o (axis g r b) (size g r b)

def drift (o : ℝ) (g : Chart) (r : ℝ) := o^2*⟪normal g r,g.center r⟫/2

def push (o : ℝ) (g : Chart) (r : ℝ) :=
  triple (-drift o g r) (o*(normal g r).re) (o*(normal g r).im)

def deviation (o : ℝ) (g : Chart) (r b c : ℝ) (z : ℂ) :=
  (4*o^2/(4+‖o • z‖^2)) * (c-b) * ⟪normal g r,z-g.center r⟫

theorem level_eq (hn : ‖normal g r‖ = 1) (o b : ℝ) :
    level o g r b = offset o (g.center r) (g.radius r) + b*drift o g r := by
  rw [level,offset,axis,size,norm_add_sq_real,real_inner_smul_right,real_inner_comm,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),offset,drift]
  ring

theorem hub_eq (hn : ‖normal g r‖ = 1) (o b : ℝ) :
    hub o g r b = pole o (g.center r) (g.radius r) + b • push o g r := by
  have he := level_eq hn o b
  unfold level at he
  apply space_ext <;> simp only [hub,pole,push,triple_zero,triple_one,triple_two,he,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    first | ring1 | (simp only [axis,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring)

theorem gap (hn : ‖normal g r‖ = 1) (b : ℝ) (z : ℂ) :
    size g r b ^ 2 - dist z (axis g r b) ^ 2 =
      (g.radius r)^2 - dist z (g.center r)^2 + 2*b*⟪normal g r,z-g.center r⟫ := by
  rw [size,Real.sq_sqrt (by positivity),axis,dist_eq_norm,dist_eq_norm,← sub_sub,
    norm_sub_sq_real (z-g.center r),real_inner_smul_right,real_inner_comm,norm_smul,hn,
    mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem deviation_eq (hn : ‖normal g r‖ = 1) (hz : z ∈ sphere (axis g r b) (size g r b))
    (o c : ℝ) :
    ⟪hub o g r c,lift o z⟫ = level o g r c + deviation o g r b c z := by
  have hh := gap hn b z
  rw [mem_sphere] at hz
  rw [hz] at hh
  rw [hub,level,← sub_eq_iff_eq_add',equation,gap hn,deviation]
  linear_combination -(2*o^2/(4+‖o • z‖^2)) * hh

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
