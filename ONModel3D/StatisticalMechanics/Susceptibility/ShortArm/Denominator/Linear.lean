module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Definition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Linearity of complex insertions and their real normalization
when the perturbation vanishes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator

open MeasureTheory LeeYang
open Response (avg Z_zero)

variable {I : Type*} [Fintype I] {N : ℕ+}
  {H : (I → Spin N) → ℝ} {f X Y : (I → Spin N) → ℂ}

theorem avg_zero (H F : (I → Spin N) → ℝ) :
    avg H 0 (fun σ => (F σ : ℂ)) = (mean H F : ℂ) := by
  simp only [avg, Z_zero, Pi.zero_apply, add_zero, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, integral_complex_ofReal, mean, Complex.ofReal_div]

theorem avg_smul (H : (I → Spin N) → ℝ) (f : (I → Spin N) → ℂ) (z : ℂ)
    (X : (I → Spin N) → ℂ) :
    avg H f (fun σ => z * X σ) = z * avg H f X := by
  simp only [avg, mul_assoc, integral_const_mul, mul_div_assoc]

omit [Fintype I] in
theorem continuous_weight (hH : Continuous H) (hf : Continuous f) :
    Continuous fun σ => Complex.exp ((H σ : ℂ) + f σ) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hH).add hf)

theorem avg_add (hH : Continuous H) (hf : Continuous f) (hx : Continuous X) (hy : Continuous Y) :
    avg H f (fun σ => X σ + Y σ) = avg H f X + avg H f Y := by
  have hw := continuous_weight hH hf
  simp only [avg, add_mul]
  rw [integral_add ((hx.fun_mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hy.fun_mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)), add_div]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator
