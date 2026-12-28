module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Difference

/-! # Axiswise remainder identities for centered lattice differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

theorem step_one (a : Spacing) (f : Site → ℝ) (i : Fin 3) (z : Site) :
    f (z+axisStep i) - f z = a.val * increment a (axisStep i) f z :=
  (mul_inv_cancel_left₀ a.property.ne' _).symm

theorem step_two (a : Spacing) (f : Site → ℝ) (i : Fin 3) (z : Site) :
    f (z+axisStep i) - (f z + a.val * diff a i f z) =
      a.val^2/2 * increment a (axisStep i) (increment a (axisStep i) f) (z-axisStep i) := by
  have ha := a.property.ne'
  simp only [diff,increment,sub_add_cancel]
  field_simp
  ring

def cube (a : Spacing) (i : Fin 3) (f : Site → ℝ) :=
  increment a (axisStep i) (increment a (axisStep i) (increment a (axisStep i) f))

theorem step_three (a : Spacing) (f : Site → ℝ) (i : Fin 3) (z : Site) :
    f (z+axisStep i) - (f z + a.val * diff a i f z + a.val^2/2 * diff a i (diff a i f) z) =
      -(a.val^3/8) * (cube a i f (z-axisStep i) - cube a i f (z-axisStep i-axisStep i)) := by
  have ha := a.property.ne'
  simp only [diff,cube,increment,sub_add_cancel,add_sub_cancel_right]
  field_simp
  ring

theorem step_four (a : Spacing) (f : Site → ℝ) (i : Fin 3) (z : Site) :
    f (z+axisStep i) - (f z + a.val * diff a i f z + a.val^2/2 * diff a i (diff a i f) z) =
      -(a.val^4/8) * increment a (axisStep i) (cube a i f) (z-axisStep i-axisStep i) := by
  have ha := a.property.ne'
  rw [step_three,increment,sub_add_cancel,← mul_assoc]
  congr 1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
