module

public import ONModel3D.StatisticalMechanics.LeeYang.Potential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The real part of the two complex insertions in continuity/last-axis.md,
lines 22–34. Reflection symmetry is unnecessary for this comparison. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory

private theorem normalize {p a b c d u v : ℝ} (hp : 0 < p)
    (h : (u-v)*p ≤ a*c-b*d) : u/p - a/p * (c/p) ≤ v/p - b/p * (d/p) := by
  field_simp
  linarith only [h]

private theorem pair_re (x y u v w : ℝ) :
    (((u : ℂ) - Complex.I * (v : ℂ)) * (((x : ℂ) - Complex.I * (y : ℂ)) * (w : ℂ))).re =
      x*u*w - y*v*w := by
  rw [Complex.mul_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {I : Type*} [Fintype I] {N : ℕ+} {H X Y U V : (I → Spin N) → ℝ}

private theorem re_integral {f : (I → Spin N) → ℂ} (hf : Continuous f) :
    (∫ σ, f σ ∂prior I N).re = ∫ σ, (f σ).re ∂prior I N :=
  (integral_re (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

private theorem im_integral {f : (I → Spin N) → ℂ} (hf : Continuous f) :
    (∫ σ, f σ ∂prior I N).im = ∫ σ, (f σ).im ∂prior I N :=
  (integral_im (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem covariance_le_of_complex (hH : Continuous H) (hX : Continuous X) (hY : Continuous Y)
    (hU : Continuous U) (hV : Continuous V) (hp : 0 < partition H)
    (h : ((∫ σ, ((U σ : ℂ) - Complex.I * (V σ : ℂ)) *
        (((X σ : ℂ) - Complex.I * (Y σ : ℂ)) * (Real.exp (H σ) : ℂ)) ∂prior I N) *
        (partition H : ℂ)).re ≤
      ((∫ σ, ((X σ : ℂ) - Complex.I * (Y σ : ℂ)) * (Real.exp (H σ) : ℂ) ∂prior I N) *
        (∫ σ, ((U σ : ℂ) - Complex.I * (V σ : ℂ)) * (Real.exp (H σ) : ℂ) ∂prior I N)).re) :
    covariance H X U ≤ covariance H Y V := by
  have hf : Continuous (fun σ => (X σ : ℂ) - Complex.I * (Y σ : ℂ)) :=
    (Complex.continuous_ofReal.comp hX).sub
      ((Complex.continuous_ofReal.comp hY).const_mul Complex.I)
  have hg : Continuous (fun σ => (U σ : ℂ) - Complex.I * (V σ : ℂ)) :=
    (Complex.continuous_ofReal.comp hU).sub
      ((Complex.continuous_ofReal.comp hV).const_mul Complex.I)
  have hw : Continuous (fun σ => (Real.exp (H σ) : ℂ)) := Complex.continuous_ofReal.comp hH.rexp
  rw [Complex.re_mul_ofReal, Complex.mul_re, re_integral (hg.fun_mul (hf.fun_mul hw)),
    re_integral (hf.fun_mul hw), re_integral (hg.fun_mul hw), im_integral (hf.fun_mul hw),
    im_integral (hg.fun_mul hw)] at h
  simp only [pair_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    sub_zero, zero_sub, neg_mul, integral_neg, mul_neg, neg_neg] at h
  rw [integral_sub (((hX.fun_mul hU).fun_mul hH.rexp).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((hY.fun_mul hV).fun_mul hH.rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _))] at h
  exact normalize hp h

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
