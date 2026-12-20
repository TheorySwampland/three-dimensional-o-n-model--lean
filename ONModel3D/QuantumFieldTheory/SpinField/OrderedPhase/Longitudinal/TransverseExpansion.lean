module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DoubleOdd
import Mathlib.Tactic.Ring

/-! The transverse wave of each of the first three powers of the observed
axis in longitudinal-zero/short.md, lines 58–75. Expand the readings on
the sphere before discarding the terms odd in both transverse axes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {x y z : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem observed_sq (x y : Fin N) (c d : ℝ) :
    observedAxis x y c d ^ 2 =
      c^2 • (axisValue x ^ 2) + (2*c*d) • (axisValue x * axisValue y) +
        d^2 • (axisValue y ^ 2) := by
  funext s
  simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    axisValue, observedAxis]
  ring

theorem HasWave.transverse_one (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    W (axisValue z * observedAxis x y c d) = c • W (axisValue x * axisValue z) := by
  have he : axisValue z * observedAxis x y c d =
      c • (axisValue x * axisValue z) + d • (axisValue y * axisValue z) := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, axisValue, observedAxis]
    ring
  have ho : W (axisValue y * axisValue z) = 0 := by
    simpa only [pow_zero, one_mul] using hw.double_odd_power hν hN hβ hxy hxz hyz 0 (by decide)
  rw [he, map_add, map_smul, map_smul, ho, smul_zero, add_zero]

theorem HasWave.transverse_two (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    W (axisValue z * observedAxis x y c d ^ 2) =
      c^2 • W (axisValue x ^ 2 * axisValue z) + d^2 • W (axisValue z * axisValue y ^ 2) := by
  have he : axisValue z * observedAxis x y c d ^ 2 =
      c^2 • (axisValue x ^ 2 * axisValue z) +
        (2*c*d) • (axisValue x * axisValue y * axisValue z) +
        d^2 • (axisValue z * axisValue y ^ 2) := by
    rw [observed_sq]
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have ho : W (axisValue x * axisValue y * axisValue z) = 0 := by
    simpa only [pow_one] using hw.double_odd_power hν hN hβ hxy hxz hyz 1 (by decide)
  simp only [he, map_add, map_smul, ho, smul_zero, add_zero]

theorem HasWave.transverse_three (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c d : ℝ) :
    W (axisValue z * observedAxis x y c d ^ 3) =
      c^3 • W (axisValue x ^ 3 * axisValue z) +
        (3*c*d^2) • W (axisValue x * axisValue z * axisValue y ^ 2) := by
  have he : axisValue z * observedAxis x y c d ^ 3 =
      c^3 • (axisValue x ^ 3 * axisValue z) +
        (3*c^2*d) • (axisValue x ^ 2 * axisValue y * axisValue z) +
        (3*c*d^2) • (axisValue x * axisValue z * axisValue y ^ 2) +
        d^3 • (axisValue y * axisValue z * axisValue y ^ 2) := by
    funext s
    simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      axisValue, observedAxis]
    ring
  have ho := hw.double_odd_power hν hN hβ hxy hxz hyz 2 le_rfl
  have hs := hw.double_odd_square hν hN hβ hxy hxz hyz y
  simp only [he, map_add, map_smul, ho, hs, smul_zero, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
