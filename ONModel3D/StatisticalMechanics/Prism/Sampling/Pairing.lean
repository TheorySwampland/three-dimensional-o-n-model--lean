module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Wave
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Fourier
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Decay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Odd Fourier pairing in prism/sampling.md, lines 74–95. At finite
column length the density is integrable, so that the sine integral and
the integral against the transformed test can be exchanged directly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex
open scoped ContDiff

variable {g w : ℝ → ℂ}

theorem integrable_fourier_of_compact (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Integrable (fourier g) := by
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hs
  refine (integrable_inv_one_add_sq.const_mul (decayConstant g)).mono'
    (continuous_fourier hi).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖laplace g (-((y : ℂ) * I))‖ ≤ _
  simpa [div_eq_mul_inv] using norm_laplace_le_of_tsupport hc hs (-((y : ℂ) * I)) 0
    (fun t _ => by simp)

theorem integral_sin_fourier (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (a : ℝ) :
    (∫ x : ℝ, (Real.sin (x*a) : ℂ) * fourier g x) =
      (Real.pi : ℂ) / I * (g a - g (-a)) := by
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hs
  have hf := integrable_fourier_of_compact hc hs
  let K (b x : ℝ) := exp ((x : ℂ) * I * b) * fourier g x
  have hk (b : ℝ) : Integrable (K b) := by
    have h : Continuous (fun x : ℝ => exp ((x : ℂ) * I * b)) := by fun_prop
    exact hf.bdd_mul (c := 1) h.aestronglyMeasurable (ae_of_all _ fun x => by
      simp [Complex.norm_exp, Complex.mul_re])
  have he (b : ℝ) : (∫ x, K b x) = (2 * (Real.pi : ℂ)) * g b :=
    fourier_inversion hc.continuous hi hf b
  have hp (x : ℝ) : (Real.sin (x*a) : ℂ) * fourier g x =
      (I/2) * (K (-a) x - K a x) := by
    rw [ofReal_sin, sin, ofReal_mul]
    unfold K
    rw [ofReal_neg, show -((x : ℂ) * a) * I = (x : ℂ) * I * -a by ring,
      show (x : ℂ) * a * I = (x : ℂ) * I * a by ring]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_sub (hk (-a)) (hk a), he, he,
    div_eq_mul_inv (Real.pi : ℂ), inv_I]
  ring

theorem integral_wave_fourier (hw : Integrable w) (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ x : ℝ, wave w x * fourier g x) =
      (Real.pi : ℂ) / I * ∫ t : ℝ, (g (Real.exp (t/2)) - g (-Real.exp (t/2))) * w t := by
  let H (x t : ℝ) : ℂ := Real.sin (x * Real.exp (t/2))
  have hh : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hi : Integrable (Function.uncurry (fun x t => H x t * (fourier g x * w t)))
      ((volume : Measure ℝ).prod volume) := by
    refine ((integrable_fourier_of_compact hc hs).mul_prod hw).bdd_mul (c := 1)
      hh.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    unfold H
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  calc
    _ = ∫ x : ℝ, ∫ t : ℝ, H x t * (fourier g x * w t) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [wave, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun t => by unfold H; ring)
    _ = ∫ t : ℝ, ∫ x : ℝ, H x t * (fourier g x * w t) := integral_integral_swap hi
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp_rw [← mul_assoc]
      rw [integral_mul_const, show (∫ x : ℝ, H x t * fourier g x) = _ from
        integral_sin_fourier hc hs (Real.exp (t/2))]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
