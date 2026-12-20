module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.EqualSquares
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The second bisector rotation in longitudinal-zero/short.md, lines 17–28.
Take the odd part of the rotated difference of the two mixed readings.
All products are formed on actual spin functions before passing to the wave. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {x y z w : Fin N} {c β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

private theorem odd_oblique_difference (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwy : w ≠ y) (hwz : w ≠ z) (hc : c^2 + c^2 = 1) (k : ℕ) :
    oddPart z ((axisValue x ^ k * axisValue z * axisValue y ^ 2 -
        axisValue x ^ k * axisValue z * axisValue w ^ 2) ∘ rotateSpin (oblique hyz.symm hc)) =
      c^3 • (axisValue x ^ k * axisValue z ^ 3 -
        axisValue x ^ k * axisValue z * axisValue y ^ 2 -
        (2 : ℝ) • (axisValue x ^ k * axisValue z * axisValue w ^ 2)) := by
  let R := oblique hyz.symm hc
  have hrx (s : Spin N) : axisValue x (rotateSpin R s) = axisValue x s :=
    oblique_other hyz.symm hc hxz hxy s.val
  have hrw (s : Spin N) : axisValue w (rotateSpin R s) = axisValue w s :=
    oblique_other hyz.symm hc hwz hwy s.val
  have hrz (s : Spin N) : axisValue z (rotateSpin R s) = c * axisValue z s + c * axisValue y s :=
    oblique_first hyz.symm hc s.val
  have hry (s : Spin N) : axisValue y (rotateSpin R s) = c * axisValue z s - c * axisValue y s :=
    oblique_second hyz.symm hc s.val
  unfold R at hrx hrw hrz hry
  funext s
  simp only [oddPart_apply, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.smul_apply, smul_eq_mul, hrx, hrw, hrz, hry, axisValue_flip_other hxz,
    axisValue_flip_other hyz, axisValue_flip_other hwz, axisValue_flip_self]
  linear_combination c * (axisValue x s)^k * axisValue z s * (axisValue w s)^2 * hc

theorem HasWave.cube_mixed (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (k : ℕ) (hk : k ≤ 1) :
    W (axisValue x ^ k * axisValue z ^ 3) =
      (3 : ℝ) • W (axisValue x ^ k * axisValue z * axisValue y ^ 2) := by
  obtain ⟨w, hwx, hwy, hwz⟩ := exists_unused_axis hN x y z
  have he := hw.equal_mixed_squares hν hN hβ hxy hxz hwx.symm hyz hwy.symm hwz.symm k hk
  have hd (a : Fin N) : DegreeLE 4 (axisValue x ^ k * axisValue z * axisValue a ^ 2) :=
    ((((degree_axisValue x).pow k).mul (degree_axisValue z)).mul
      ((degree_axisValue a).pow 2)).mono (by omega)
  let G := axisValue x ^ k * axisValue z * axisValue y ^ 2 -
    axisValue x ^ k * axisValue z * axisValue w ^ 2
  have hG : DegreeLE 4 G := (hd y).sub (hd w)
  have hg : W G = 0 := by
    unfold G
    rw [map_sub, he, sub_self]
  let R := oblique hyz.symm oblique_equal_unit
  have hr := hw.zero_rotate hν (by omega) hβ R
    (oblique_other hyz.symm oblique_equal_unit hxz hxy) hG hg
  have ho := hw.odd_zero hν (by omega) hβ hxz (hG.rotate R) hr
  unfold G R at ho
  rw [odd_oblique_difference hxy hxz hyz hwy hwz, map_smul] at ho
  have hz := (smul_eq_zero.mp ho).resolve_left (by positivity)
  rw [map_sub, map_sub, map_smul, ← he, sub_eq_zero, sub_eq_iff_eq_add] at hz
  rw [hz]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
