module

public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-! Angular-frequency Fourier transform in prism/sampling.md, lines
32–37, 46–51 and 84–96. The frequency change from Mathlib's convention
produces the factor `2π` in the unnormalized inverse integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory
open scoped FourierTransform

def fourier (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-((y : ℂ) * Complex.I) * (t : ℂ)) * f t

theorem fourier_scale (f : ℝ → ℂ) (y : ℝ) : 𝓕 f y = fourier f (2 * Real.pi * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul, fourier]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 2
  ring

variable {f : ℝ → ℂ}

theorem continuous_fourier (hf : Integrable f) : Continuous (fourier f) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hp : 0 < 2 * Real.pi := by positivity
  have he : fourier f = (𝓕 f) ∘ (fun y => y / (2 * Real.pi)) := by
    funext y
    rw [Function.comp_apply, fourier_scale, mul_div_cancel₀ _ hp.ne']
  rw [he]
  exact hc.comp (continuous_id.div_const _)

theorem fourier_inversion (hc : Continuous f) (hf : Integrable f)
    (hg : Integrable (fourier f)) (x : ℝ) :
    (∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I * (x : ℂ)) * fourier f y) =
      (2 * (Real.pi : ℂ)) * f x := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : Integrable (𝓕 f) := by
    simpa only [← fourier_scale] using hg.comp_mul_left' hp.ne'
  let g (y : ℝ) := Complex.exp ((y : ℂ) * Complex.I * (x : ℂ)) * fourier f y
  have he : (∫ y : ℝ, g (2 * Real.pi * y)) = f x := by
    refine Eq.trans ?_ (congrFun (hc.fourierInv_fourier_eq hf hi) x)
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, fourier_scale, smul_eq_mul, Real.inner_apply, Complex.ofReal_mul]
    congr 2
    ring
  calc
    _ = (2 * Real.pi) • (∫ y : ℝ, g (2 * Real.pi * y)) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp), smul_inv_smul₀ hp.ne']
    _ = _ := by rw [he, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
