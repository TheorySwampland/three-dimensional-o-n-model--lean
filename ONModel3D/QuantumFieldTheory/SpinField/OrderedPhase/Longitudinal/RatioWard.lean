module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TransverseMean
import Mathlib.Tactic.Ring

/-! The coefficient of the transverse reading in longitudinal-zero/short.md,
lines 47–48 and proof.md (6). The companion axis determines the ratio.
Subtracting that multiple of the transverse coordinate gives zero long wave. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β c d : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {x y z : Fin N}
    {P R : Spin N → ℝ}

theorem axisDerivative_product (hxz : x ≠ z)
    (h₁ : RotationDerivative (axisGenerator x z) P (fun s => -c * axisValue z s * R s)) :
    RotationDerivative (axisGenerator x z) (axisValue z * P)
      (fun s => axisValue x s * P s - c * (axisValue z s)^2 * R s) := by
  refine ((axisDerivative_second hxz).mul h₁).congr_deriv fun s => ?_
  ring

private theorem axisMean_product_derivative (ν : ProbabilityMeasure (SpinConfiguration N))
    (x z : Fin N) (c : ℝ) (hP : Continuous P) (hR : Continuous R) :
    axisMean ν (fun s => axisValue x s * P s - c * (axisValue z s)^2 * R s) =
      axisMean ν (axisValue x * P) - c * axisMean ν (axisValue z ^ 2 * R) := by
  have he : (fun s => axisValue x s * P s - c * (axisValue z s)^2 * R s) =
      axisValue x * P - c • (axisValue z ^ 2 * R) := by
    funext s
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, mul_assoc]
  rw [he, axisMean_sub ν ((degree_axisValue x).isPolynomial.continuous.mul hP)
    ((((degree_axisValue z).isPolynomial.continuous.pow 2).mul hR).const_smul c), axisMean_smul]

theorem axisMean_transverse_product (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val)
    (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₂ : RotationDerivative (axisGenerator y z) P (fun s => -d * axisValue z s * R s))
    (hR : Continuous R) :
    axisMean ν (axisValue y * P) = d * axisMean ν (axisValue z ^ 2 * R) := by
  have hz := axisMean_derivative_zero hν hN hβ hxy hxz (axisDerivative_product hyz h₂)
  rw [axisMean_product_derivative ν y z d h₂.continuous hR] at hz
  exact sub_eq_zero.mp hz

theorem readingRatio_derivative (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val)
    (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hd : 0 < d)
    (h₁ : RotationDerivative (axisGenerator x z) P (fun s => -c * axisValue z s * R s))
    (h₂ : RotationDerivative (axisGenerator y z) P (fun s => -d * axisValue z s * R s))
    (hR : Continuous R) :
    axisMean ν (fun s => axisValue x s * P s - c * (axisValue z s)^2 * R s) /
        spontaneousMagnetization N β = readingRatio ν (otherAxis x y c d) P := by
  have he : otherAxis x y c d * P = d • (axisValue x * P) - c • (axisValue y * P) := by
    funext s
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, otherAxis,
      axisValue, sub_mul, mul_assoc]
  have hc (i : Fin N) := (degree_axisValue i).isPolynomial.continuous.mul h₁.continuous
  rw [axisMean_product_derivative ν x z c h₁.continuous hR, readingRatio,
    axisMean_companion hν hxy, he, axisMean_sub ν ((hc x).const_smul d) ((hc y).const_smul c),
    axisMean_smul, axisMean_smul, axisMean_transverse_product hν hN hβ hxy hxz hyz h₂ hR,
    div_eq_div_iff hm.ne' (mul_pos hd hm).ne']
  ring

theorem HasWave.zero_weighted_of_span (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hd : 0 < d) (hP : DegreeLE 3 P)
    (h₁ : RotationDerivative (axisGenerator x z) P (fun s => -c * axisValue z s * R s))
    (h₂ : RotationDerivative (axisGenerator y z) P (fun s => -d * axisValue z s * R s))
    (hR : Continuous R) (hs : W (axisValue z * P) ∈ Submodule.span ℝ {W (axisValue z)}) :
    W (Sparse.weightedProduct P (axisValue z) (readingRatio ν (otherAxis x y c d) P)) = 0 := by
  have hdeg : DegreeLE 4 (axisValue z * P) := (degree_axisValue z).mul hP
  have he := hw.eq_smul_of_span hν hN hβ hm hxz hdeg (axisDerivative_product hxz h₁) hs
  rw [readingRatio_derivative hν hN hβ hm hxy hxz hyz hd h₁ h₂ hR] at he
  have hwgt (a : ℝ) : Sparse.weightedProduct P (axisValue z) a =
      axisValue z * P - a • axisValue z := by
    funext s
    simp only [Sparse.weightedProduct, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, mul_comm (axisValue z s) a]
  rw [hwgt, map_sub, map_smul, he, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
