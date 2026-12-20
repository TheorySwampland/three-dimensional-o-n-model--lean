module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisDerivative
import Mathlib.Tactic.Ring

/-! Rotation of the radial readings from continuity/small.md, lines 43–51,
and embedding/association/harmonic.md, lines 27–41. The generator sends the
first coordinate to minus the second and the second to the first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Longitudinal

variable {N : ℕ+} {T : Spin N → ℝ}

theorem degree_tilted (x y : Fin N) (hT : DegreeLE 2 T) (c d : ℝ) :
    DegreeLE 2 (tilted (axisValue x) (axisValue y) T c d) :=
  ((degree_observedAxis x y c d).pow 2).add hT

theorem degree_mixed (x y : Fin N) (c d : ℝ) :
    DegreeLE 2 (mixed (axisValue x) (axisValue y) c d) :=
  (degree_observedAxis x y c d).mul (degree_otherAxis x y c d)

variable {x y z : Fin N}

theorem rotation_extra (hxz : x ≠ z) (hyz : y ≠ z) :
    RotationDerivative (axisGenerator x y) (axisValue z ^ 2) 0 := by
  refine ((axisDerivative_other hxz hyz).pow 2).congr_deriv fun s => ?_
  simp

theorem tilted_derivative (hxy : x ≠ y) (ht : RotationDerivative (axisGenerator x y) T 0)
    (c d : ℝ) :
    RotationDerivative (axisGenerator x y) (tilted (axisValue x) (axisValue y) T c d)
      ((2 : ℝ) • mixed (axisValue x) (axisValue y) c d) := by
  refine (((axisDerivative_observed_xy hxy c d).pow 2).add ht).congr_deriv fun s => ?_
  change (↑(2 : ℕ) : ℝ) * observedAxis x y c d s ^ (2-1) * otherAxis x y c d s + 0 =
    2 * (observedAxis x y c d s * otherAxis x y c d s)
  simp [mul_assoc]

theorem tilted_square_derivative (hxy : x ≠ y)
    (ht : RotationDerivative (axisGenerator x y) T 0) (c d : ℝ) :
    RotationDerivative (axisGenerator x y) (tilted (axisValue x) (axisValue y) T c d ^ 2)
      ((4 : ℝ) • (mixed (axisValue x) (axisValue y) c d *
        tilted (axisValue x) (axisValue y) T c d)) := by
  refine ((tilted_derivative hxy ht c d).pow 2).congr_deriv fun s => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Nat.cast_ofNat, pow_one,
    show (2 : ℕ) - 1 = 1 from rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
