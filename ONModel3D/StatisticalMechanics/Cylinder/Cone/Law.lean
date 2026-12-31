module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Tube
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic

/-! Normalize the cone partition function by the actual real-field
partition function of the torus. Centering the reading only multiplies
its generating function by a nonvanishing exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory
open LeeYang (prior partition partition_pos)
open FixedCenter.Large.Response (tilt continuous_tilt integral_fieldLaw_eq_mean)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldLaw)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {h β C : ℝ}

theorem integral_complex (β : ℝ) (p : Site →+ T) (h : ℝ) {F : (T → Spin N) → ℂ}
    (hF : Continuous F) :
    (∫ σ, F σ ∂(fieldLaw β p (0 : Fin N) h).toMeasure) =
      (∫ σ, F σ * (Real.exp (tilt β p 0 h σ) : ℂ) ∂prior T N) /
        (partition (tilt β p (0 : Fin N) h) : ℂ) := by
  have hc : Continuous fun σ => F σ * (Real.exp (tilt β p 0 h σ) : ℂ) :=
    hF.mul (Complex.continuous_ofReal.comp (continuous_tilt β p 0 h).rexp)
  rw [← integral_re_add_im (hF.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_re_add_im (μ := prior T N) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal, integral_fieldLaw_eq_mean, LeeYang.mean]
  have he (a b c : ℝ) : ((a / c : ℝ) : ℂ) + ((b / c : ℝ) : ℂ) * Complex.I =
      ((a:ℂ) + (b:ℂ) * Complex.I) / c := by
    push_cast
    ring
  exact he _ _ _

theorem mgf_nonzero (p : Site →+ T) (hβ : 0 ≤ β)
    {g : Fin N → T → ℝ} (hC : 0 ≤ C) (hg : ∀ i x, |g i x| ≤ C) {z : ℂ}
    (ha : N.val * (‖z‖ * C) < h/2) :
    complexMGF (linear g) (fieldLaw β p (0 : Fin N) h).toMeasure z ≠ 0 := by
  let w (i : Fin N) (x : T) : ℂ := z * g i x
  have hw (i : Fin N) (x : T) : ‖w i x‖ ≤ ‖z‖ * C := by
    rw [show w i x = z * g i x from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg i x) (norm_nonneg z)
  have hn := nonzero p hβ (mul_nonneg (norm_nonneg _) hC) hw ha
  rw [complexMGF, integral_complex β p h (F := fun σ => Complex.exp (z * linear g σ))
    ((Complex.continuous_ofReal.comp (continuous_linear g)).const_mul z).cexp]
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos (continuous_tilt β p (0 : Fin N) h)).ne')
  refine ne_of_eq_of_ne (integral_congr_ae (ae_of_all _ fun σ => ?_)) hn
  simp only [Complex.exp_add, ← Complex.ofReal_exp, insert, w, linear, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

theorem shifted_nonzero (p : Site →+ T) (hβ : 0 ≤ β)
    {g : Fin N → T → ℝ} (hC : 0 ≤ C) (hg : ∀ i x, |g i x| ≤ C) (b : ℝ) {z : ℂ}
    (ha : N.val * (‖z‖ * C) < h/2) :
    complexMGF (fun σ => linear g σ - b) (fieldLaw β p (0 : Fin N) h).toMeasure z ≠ 0 := by
  have hn := div_ne_zero (mgf_nonzero p hβ hC hg ha) (Complex.exp_ne_zero (z * b))
  simp only [complexMGF, Complex.ofReal_sub, mul_sub, Complex.exp_sub, integral_div]
  exact hn

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
