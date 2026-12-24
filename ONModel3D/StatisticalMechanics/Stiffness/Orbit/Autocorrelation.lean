module

public import ONModel3D.StatisticalMechanics.Stiffness.Definition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! The normalized autocorrelation of a path, and its two-sided Laplace transform
as a product of two transforms of the path. On the imaginary axis the transform
is a squared modulus, continuity/orbit-score.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

variable {f : ℝ → ℝ}


/-- The two-sided Laplace transform of a path. -/
def laplace (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ s : ℝ, (f s : ℂ) * exp (z * s)

/-- The integral of the square of a path. -/
def energy (f : ℝ → ℝ) : ℝ := ∫ s, f s ^ 2

/-- The autocorrelation of a path, equal to one at the origin. -/
def corr (f : ℝ → ℝ) (t : ℝ) : ℝ := (∫ s, f s * f (s + t)) / energy f

theorem integrable_laplace (hf : Continuous f) (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s))
    (z : ℂ) : Integrable fun s : ℝ => (f s : ℂ) * exp (z * s) := by
  have hc : Continuous fun s : ℝ => (f s : ℂ) * exp (z * s) := by fun_prop
  refine (hi z.re).norm.congr' hc.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  simp [norm_exp, Real.abs_exp]

/-- The transform of a nonnegative function with all exponential moments is entire. -/
theorem differentiable_laplace (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t)
    (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s)) : Differentiable ℂ (laplace f) := by
  have hm : Measurable fun t => ENNReal.ofReal (f t) := hf.ennreal_ofReal
  let μ : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (f t)
  have h1 (z : ℂ) : laplace f z = complexMGF id μ z := by
    rw [complexMGF, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), laplace]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [ENNReal.toReal_ofReal (h0 t), id, real_smul]
  have h2 : integrableExpSet id μ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    change Integrable (fun t : ℝ => Real.exp (x * t)) μ
    rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hi x).congr (ae_of_all _ fun t => ?_)
    simp only [ENNReal.toReal_ofReal (h0 t), smul_eq_mul]
  rw [funext h1]
  exact fun z => (hasDerivAt_complexMGF (by simp [h2])).differentiableAt

theorem laplace_zero : laplace f 0 = (∫ s, f s : ℝ) := by
  simp only [laplace, zero_mul, exp_zero, mul_one]
  exact integral_ofReal

theorem laplace_neg_mul_I (y : ℝ) : laplace f (-(y * I)) = conj (laplace f (y * I)) := by
  rw [laplace, laplace, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp [← exp_conj]

/-- The shear of the plane turns the kernel of the transform into a product. -/
theorem integrable_shear (hf : Continuous f)
    (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s)) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ => (f p.1 * f (p.1 + p.2) : ℝ) * exp (z * p.2)) := by
  have h := (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable
    ((integrable_laplace hf hi (-z)).mul_prod (integrable_laplace hf hi z))
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply]
  rw [mul_mul_mul_comm, ← exp_add]
  push_cast
  congr 2
  ring

theorem integral_corr (he : energy f ≠ 0) (z : ℂ) (t : ℝ) :
    ∫ s, ((f s * f (s + t) : ℝ) : ℂ) * exp (z * t) = energy f * ((corr f t : ℂ) * exp (z * t)) := by
  have h1 : ∫ s, ((f s * f (s + t) : ℝ) : ℂ) = ((∫ s, f s * f (s + t) : ℝ) : ℂ) := integral_ofReal
  have h2 : (energy f : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  rw [integral_mul_const, h1, corr]
  push_cast
  field_simp

theorem integrable_corr_exp (hf : Continuous f)
    (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s)) (he : energy f ≠ 0) (z : ℂ) :
    Integrable fun t => (corr f t : ℂ) * exp (z * t) := by
  have h := (integrable_shear hf hi z).swap.integral_prod_left.const_mul (energy f : ℂ)⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [integral_corr he z t, inv_mul_cancel_left₀ (ofReal_ne_zero.mpr he)]

/-- The transform of the autocorrelation. -/
theorem integral_corr_exp (hf : Continuous f)
    (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s)) (he : energy f ≠ 0) (z : ℂ) :
    ∫ t, (corr f t : ℂ) * exp (z * t) = laplace f z * laplace f (-z) / energy f := by
  have he' : (energy f : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  rw [eq_div_iff he', mul_comm _ (energy f : ℂ), ← integral_const_mul]
  simp only [← integral_corr he z _]
  rw [integral_integral_swap (f := fun t s => ((f s * f (s + t) : ℝ) : ℂ) * exp (z * t))
    (integrable_shear hf hi z).swap]
  have h (s : ℝ) : ∫ t, ((f s * f (s + t) : ℝ) : ℂ) * exp (z * t) =
      laplace f z * ((f s : ℂ) * exp (-z * s)) := by
    rw [laplace, ← integral_add_left_eq_self (fun t : ℝ => (f t : ℂ) * exp (z * t)) s,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [mul_mul_mul_comm, mul_comm (f (s + t) : ℂ), ← exp_add]
    push_cast
    congr 2
    ring
  simp only [h]
  rw [integral_const_mul]
  rfl

/-- On the imaginary axis the transform is nonnegative. -/
theorem integral_corr_I (hf : Continuous f)
    (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s)) (he : energy f ≠ 0) (y : ℝ) :
    ∫ t, (corr f t : ℂ) * exp (y * I * t) = (‖laplace f (y * I)‖ ^ 2 / energy f : ℝ) := by
  rw [integral_corr_exp hf hi he, laplace_neg_mul_I, mul_conj, normSq_eq_norm_sq]
  push_cast
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
