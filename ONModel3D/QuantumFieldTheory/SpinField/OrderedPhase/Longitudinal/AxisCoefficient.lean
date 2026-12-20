module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisVariance
import Mathlib.Tactic.Linarith

/-! The coefficient of the transverse axis in longitudinal-zero/short.md,
line 85. Rotation differentiates the product into the second harmonic,
and reflection makes the longitudinal and transverse waves orthogonal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {x y : Fin N}

theorem HasWave.axis_product_eq (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 5 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (hs : W (axisValue x * axisValue y) ∈ Submodule.span ℝ {W (axisValue y)}) :
    W (axisValue x * axisValue y) =
      (axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) / spontaneousMagnetization N β) •
        W (axisValue y) := by
  have hd : RotationDerivative (axisGenerator x y) (axisValue x * axisValue y)
      (axisValue x ^ 2 - axisValue y ^ 2) := by
    refine ((axisDerivative_first hxy).mul (axisDerivative_second hxy)).congr_deriv fun s => ?_
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, neg_mul, sq, neg_add_eq_sub]
  exact hw.eq_smul_of_span hν (by omega) hβ hm hxy
    (((degree_axisValue x).mul (degree_axisValue y)).mono (by decide)) hd hs

theorem HasWave.axis_orthogonal (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 5 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) :
    ⟪W (axisValue x), W (axisValue y)⟫_ℝ = 0 := by
  have he := hw.inner_rotate hν (by omega) hβ (axisFlip y) (axisFlip_other hxy)
    ((degree_axisValue x).mono (by decide)) ((degree_axisValue y).mono (by decide))
  have hx : axisValue x ∘ rotateSpin (axisFlip y) = axisValue x :=
    funext (axisValue_flip_other hxy)
  have hy : axisValue y ∘ rotateSpin (axisFlip y) = -axisValue y :=
    funext (axisValue_flip_self y)
  rw [hx, hy, map_neg, inner_neg_right] at he
  linarith only [he]

theorem axisMoment_bounds (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    0 < axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) ∧
      axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) < spontaneousMagnetization N β := by
  refine ⟨(pow_pos hm 4).trans_le (axisMoment_lower hν (by omega) hβ hm hxy),
    (axisMoment_upper hν hN hβ hxy).trans_lt ?_⟩
  rw [sq]
  exact mul_lt_of_lt_one_right hm (spontaneousMagnetization_lt_one hν hβ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
