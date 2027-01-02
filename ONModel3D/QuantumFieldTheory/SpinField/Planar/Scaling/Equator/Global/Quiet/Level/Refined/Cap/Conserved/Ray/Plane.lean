module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two null directions in the coordinate plane have opposite characters under real rotations. The perpendicular axis is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

def phase (t : ℝ) : ℂ := (Real.cos t:ℂ) - I * Real.sin t

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_cancel (t : ℝ) : phase t * phase (-t) = 1 := by
  have h : (Real.sin t:ℂ)^2 + (Real.cos t:ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  rw [phase,phase,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,sub_neg_eq_add,
    mul_comm,← sq_sub_sq,mul_pow,Complex.I_sq,neg_one_mul,sub_neg_eq_add,add_comm]
  exact h

theorem phase_ne (t : ℝ) : phase t ≠ 0 := left_ne_zero_of_mul (show phase t * phase (-t) ≠ 0 by rw [phase_cancel]; exact one_ne_zero)

theorem phase_deriv (t : ℝ) : HasDerivAt phase ((-I)*phase t) t := by
  have h := (Real.hasDerivAt_cos t).ofReal_comp.fun_sub
    ((Real.hasDerivAt_sin t).ofReal_comp.const_mul I)
  refine h.congr_deriv ?_
  rw [phase,Complex.ofReal_neg,neg_mul,mul_sub,← mul_assoc I I,Complex.I_mul_I]
  ring

def rotation (t : ℝ) : Point 2 →L[ℝ] Point 2 :=
  (planeFrame 0 1 t).mulVecLin.toContinuousLinearMap

theorem rotation_apply (t : ℝ) (x : Point 2) : rotation t x = plane 0 1 t x :=
  plane_mulVec 0 1 t x

theorem rotation_radius (t : ℝ) (x : Point 2) : radius (rotation t x) = radius x :=
  radius_mulVec (plane_orthogonal (by decide : (0:Fin 3) ≠ 1) t) _

theorem rotation_first (t : ℝ) :
    rotation t (axis 0) = Real.cos t • axis 0 - Real.sin t • axis 1 := by
  rw [rotation_apply,plane]
  simp only [axis,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 3) ≠ 0),
    mul_zero,mul_one,add_zero,zero_sub]
  module

theorem rotation_second (t : ℝ) :
    rotation t (axis 1) = Real.sin t • axis 0 + Real.cos t • axis 1 := by
  rw [rotation_apply,plane]
  simp only [axis,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (0:Fin 3) ≠ 1),
    mul_zero,mul_one,zero_add,sub_zero]
  module

theorem rotate_up (t : ℝ) :
    Change (rotation t) (axis 0) (axis 1) (axis 0) (axis 1) (phase (-t)) := by
  intro L
  rw [rotation_first,rotation_second,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul,phase,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem rotate_down (t : ℝ) :
    Change (rotation t) (axis 0) (-axis 1) (axis 0) (-axis 1) (phase t) := by
  intro L
  simp only [rotation_first,rotation_second,map_neg,map_sub,map_add,map_smul,
    Complex.real_smul,phase]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem rotate_axis (t : ℝ) : Change (rotation t) (axis 2) 0 (axis 2) 0 1 := by
  intro L
  have h : rotation t (axis 2) = axis 2 := by
    simp [rotation_apply,plane,axis]
  rw [h,map_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
