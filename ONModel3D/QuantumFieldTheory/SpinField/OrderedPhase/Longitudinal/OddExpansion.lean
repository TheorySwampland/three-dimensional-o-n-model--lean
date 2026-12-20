module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
import Mathlib.Tactic.Ring

/-! The odd terms of the inclined-axis powers and their products with the
companion reading in longitudinal-zero/short.md, lines 58–79. These identities
hold pointwise before choosing the angle or applying the wave. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N : ℕ+} {x y : Fin N}

theorem odd_one (y : Fin N) : oddPart y 1 = 0 := by
  funext s
  simp [oddPart_apply]

private theorem observed_value (x y : Fin N) (c d : ℝ) (s : Spin N) :
    observedAxis x y c d s = c * axisValue x s + d * axisValue y s := rfl

private theorem companion_value (x y : Fin N) (c d : ℝ) (s : Spin N) :
    otherAxis x y c d s = d * axisValue x s - c * axisValue y s := rfl

theorem odd_observed_one (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (observedAxis x y c d) = d • axisValue y := by
  funext s
  simp only [oddPart_apply, observed_value, axisValue_flip_self, axisValue_flip_other hxy,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem odd_observed_two (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (observedAxis x y c d ^ 2) = (2*c*d) • (axisValue x * axisValue y) := by
  funext s
  simp only [oddPart_apply, Pi.pow_apply, observed_value, axisValue_flip_self,
    axisValue_flip_other hxy, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

theorem odd_observed_three (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (observedAxis x y c d ^ 3) =
      (3*c^2*d) • (axisValue x ^ 2 * axisValue y) + d^3 • (axisValue y ^ 3) := by
  funext s
  simp only [oddPart_apply, Pi.pow_apply, observed_value, axisValue_flip_self,
    axisValue_flip_other hxy, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
  ring

theorem odd_companion (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (otherAxis x y c d) = (-c) • axisValue y := by
  funext s
  simp only [oddPart_apply, companion_value, axisValue_flip_self, axisValue_flip_other hxy,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem odd_companion_one (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (otherAxis x y c d * observedAxis x y c d) =
      (d^2-c^2) • (axisValue x * axisValue y) := by
  funext s
  simp only [oddPart_apply, Pi.mul_apply, observed_value, companion_value,
    axisValue_flip_self, axisValue_flip_other hxy, Pi.smul_apply, smul_eq_mul]
  ring

theorem odd_companion_two (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (otherAxis x y c d * observedAxis x y c d ^ 2) =
      (2*c*d^2-c^3) • (axisValue x ^ 2 * axisValue y) - (c*d^2) • (axisValue y ^ 3) := by
  funext s
  simp only [oddPart_apply, Pi.mul_apply, Pi.pow_apply, observed_value, companion_value,
    axisValue_flip_self, axisValue_flip_other hxy, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

theorem odd_companion_three (hxy : x ≠ y) (c d : ℝ) :
    oddPart y (otherAxis x y c d * observedAxis x y c d ^ 3) =
      (c^2*(3*d^2-c^2)) • (axisValue x ^ 3 * axisValue y) +
      (d^2*(d^2-3*c^2)) • (axisValue x * axisValue y ^ 3) := by
  funext s
  simp only [oddPart_apply, Pi.mul_apply, Pi.pow_apply, observed_value, companion_value,
    axisValue_flip_self, axisValue_flip_other hxy, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
