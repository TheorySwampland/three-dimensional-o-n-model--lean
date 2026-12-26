module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Prediction
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Absolute values of the constant Fourier term after insertion of an arbitrary
character. Both the interaction coefficients and the insertion may have phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open MeasureTheory PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] (χ : E → XY.Charge V) {A B : E → ℝ}

def constant (A : E → ℝ) (v : E → Circle) (p : XY.Charge V) : ℂ :=
  ∫ θ, (p θ : ℂ) * (XY.angleWeight χ A v θ : ℂ) ∂XY.product V

theorem integrable_constant (A : E → ℝ) (v : E → Circle) (p : XY.Charge V) :
    Integrable (fun θ => (p θ : ℂ) * (XY.angleWeight χ A v θ : ℂ)) (XY.product V) :=
  ((continuous_subtypeVal.comp (map_continuous p)).mul
    (Complex.continuous_ofReal.comp (XY.continuous_angleWeight _ _ _))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem constant_one (A : E → ℝ) (p : XY.Charge V) :
    constant χ A 1 p = (XY.coefficient χ A p : ℂ) := by
  have hi := integrable_constant χ A 1 p
  apply Complex.ext
  · rw [Complex.ofReal_re]
    refine (integral_re hi).symm.trans ?_
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  · rw [Complex.ofReal_im]
    refine (integral_im hi).symm.trans ?_
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact XY.imaginary_zero χ A p

theorem real_constant (A : E → ℝ) (v : E → Circle) (p : XY.Charge V) (w : Circle) :
    (constant χ A v p * (w : ℂ)).re =
      XY.angleAverage χ A v (XY.realTest p w) * XY.partition χ A v := by
  rw [XY.angleAverage, div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne',
    constant, ← integral_mul_const]
  refine (integral_re ((integrable_constant χ A v p).mul_const (w : ℂ))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [XY.realTest, ContinuousMap.coe_mk, XY.re, Circle.coe_mul,
    RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem norm_constant (hA : ∀ e, 0 ≤ A e) (v : E → Circle) (p : XY.Charge V) :
    ‖constant χ A v p‖ ≤ XY.coefficient χ A p := by
  let w := align (constant χ A v p)
  have he : (constant χ A v p * (w : ℂ)).re = ‖constant χ A v p‖ := by
    rw [show w = _ from rfl, mul_align, Complex.ofReal_re]
  rw [← he, real_constant]
  have h₁ := XY.comparison χ hA (fun _ => le_rfl) v p w
  rw [← XY.fourier_eq] at h₁
  refine (mul_le_mul h₁ (LayerBridge.Twist.partition_le χ hA v)
    (XY.partition_pos _ _ _).le (XY.fourier_nonneg χ hA p)).trans_eq ?_
  exact div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
