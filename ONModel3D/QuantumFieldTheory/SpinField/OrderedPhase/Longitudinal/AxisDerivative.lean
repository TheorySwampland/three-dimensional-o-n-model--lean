module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RotationDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PlaneGenerator
import Mathlib.Tactic.Ring

/-! Coordinate generators and the inclined readings of longitudinal-zero/short.md,
lines 9 and 47–48. The convention is D X = -Y and D Y = X. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {x y z : Fin N}

def axisGenerator (x y : Fin N) : Infrared.Generator N :=
  Infrared.planeGenerator (EuclideanSpace.single y 1) (EuclideanSpace.single x 1)

theorem axisGenerator_norm (hxy : x ≠ y) :
    ∀ s, ‖(axisGenerator x y).op s‖ ≤ ‖s‖ := by
  unfold axisGenerator
  apply Infrared.norm_planeGenerator_apply_le
  · simp [EuclideanSpace.single, PiLp.norm_single]
  · simp [EuclideanSpace.single, PiLp.norm_single]
  · simp [EuclideanSpace.inner_single_left, hxy.symm]

theorem axisDerivative_first (hxy : x ≠ y) :
    RotationDerivative (axisGenerator x y) (axisValue x) (-axisValue y) := by
  refine (RotationDerivative.coordinate (axisGenerator x y) x).congr_deriv fun s => ?_
  simp [axisGenerator, Infrared.planeGenerator_apply, EuclideanSpace.inner_single_left,
    hxy, axisValue]

theorem axisDerivative_second (hxy : x ≠ y) :
    RotationDerivative (axisGenerator x y) (axisValue y) (axisValue x) := by
  refine (RotationDerivative.coordinate (axisGenerator x y) y).congr_deriv fun s => ?_
  simp [axisGenerator, Infrared.planeGenerator_apply, EuclideanSpace.inner_single_left,
    hxy.symm, axisValue]

theorem axisDerivative_other (hxz : x ≠ z) (hyz : y ≠ z) :
    RotationDerivative (axisGenerator x y) (axisValue z) 0 := by
  refine (RotationDerivative.coordinate (axisGenerator x y) z).congr_deriv fun s => ?_
  simp [axisGenerator, Infrared.planeGenerator_apply, hxz.symm, hyz.symm]

theorem axisDerivative_observed_xy (hxy : x ≠ y) (c d : ℝ) :
    RotationDerivative (axisGenerator x y) (observedAxis x y c d) (otherAxis x y c d) := by
  refine (((axisDerivative_first hxy).smul c).add
    ((axisDerivative_second hxy).smul d)).congr_deriv fun s => ?_
  simp only [Pi.neg_apply, axisValue, otherAxis]
  ring

theorem axisDerivative_other_xy (hxy : x ≠ y) (c d : ℝ) :
    RotationDerivative (axisGenerator x y) (otherAxis x y c d) (-observedAxis x y c d) := by
  refine (((axisDerivative_first hxy).smul d).sub
    ((axisDerivative_second hxy).smul c)).congr_deriv fun s => ?_
  simp only [Pi.neg_apply, axisValue, observedAxis]
  ring

theorem axisDerivative_observed_xz (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    RotationDerivative (axisGenerator x z) (observedAxis x y c d)
      (fun s => -c * axisValue z s) := by
  refine (((axisDerivative_first hxz).smul c).add
    ((axisDerivative_other hxy hyz.symm).smul d)).congr_deriv fun s => ?_
  simp

theorem axisDerivative_other_xz (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    RotationDerivative (axisGenerator x z) (otherAxis x y c d)
      (fun s => -d * axisValue z s) := by
  refine (((axisDerivative_first hxz).smul d).sub
    ((axisDerivative_other hxy hyz.symm).smul c)).congr_deriv fun s => ?_
  simp

theorem axisDerivative_observed_yz (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    RotationDerivative (axisGenerator y z) (observedAxis x y c d)
      (fun s => -d * axisValue z s) := by
  refine (((axisDerivative_other hxy.symm hxz.symm).smul c).add
    ((axisDerivative_first hyz).smul d)).congr_deriv fun s => ?_
  simp

theorem axisDerivative_other_yz (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    RotationDerivative (axisGenerator y z) (otherAxis x y c d)
      (fun s => c * axisValue z s) := by
  refine (((axisDerivative_other hxy.symm hxz.symm).smul d).sub
    ((axisDerivative_first hyz).smul c)).congr_deriv fun s => ?_
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
