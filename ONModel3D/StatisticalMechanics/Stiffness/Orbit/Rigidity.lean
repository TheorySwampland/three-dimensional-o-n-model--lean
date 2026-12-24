module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Transform
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Hardy
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cramer

/-! Rigidity of positive paths along a rotation orbit, continuity/orbit-score.md,
section 1, (3). If the law is invariant when the origin moves with the square of
the path as density and the mean is `exp (-a s²/2)`, then almost every path is
`exp (s L - a s²)` with a random constant `L`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P]


theorem norm_transform_le (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) (z : ℂ) :
    ‖∫ q in E, transform q z ∂P‖ ≤ ‖gaussMass a‖ * Real.exp (z.re ^ 2 / (2 * a)) := by
  rw [← h.integral_eventCorr ha]
  have hb (t : ℝ) : ‖(eventCorr P E t : ℂ) * exp (z * t)‖ ≤
      Real.exp (-(a * t ^ 2) / 2) * Real.exp (z.re * t) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (eventCorr_nonneg h E t), norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (eventCorr_le h ha E t) (Real.exp_nonneg _)
  refine (norm_integral_le_of_norm_le (integrable_gauss ha z.re) (ae_of_all _ hb)).trans ?_
  have h1 := congrArg norm (integral_gauss ha z.re)
  have h2 : ∫ t : ℝ, ((Real.exp (-(a * t ^ 2) / 2) : ℝ) : ℂ) * exp ((z.re : ℂ) * t) =
      ((∫ t : ℝ, Real.exp (-(a * t ^ 2) / 2) * Real.exp (z.re * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    push_cast
    rfl
  rw [h2, norm_real, norm_mul, norm_exp, ← ofReal_pow] at h1
  refine (le_abs_self _).trans (h1.trans_le (le_of_eq ?_))
  congr 2
  norm_cast

theorem norm_transform_I_le (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) (y : ℝ) :
    ‖∫ q in E, transform q (y * I) ∂P‖ ≤ ‖gaussMass a‖ * Real.exp (-(y ^ 2 / (2 * a))) := by
  have hi := h.integrable_transform ha (y * I)
  have hn : ∀ᵐ q ∂P, transform q (y * I) = (‖transform q (y * I)‖ : ℂ) := by
    filter_upwards [h.pos, h.ae_integrable_square ha, h.ae_integrable_exp ha] with q hp h2 h3
    have h4 := integral_corr_I q.continuous h3 (energy_pos hp h2).ne' y
    rw [integral_corr_exp q.continuous h3 (energy_pos hp h2).ne'] at h4
    change transform q (y * I) = _ at h4
    rw [h4, norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (energy_pos hp h2).le)]
  have h1 : ‖∫ q, transform q (y * I) ∂P‖ = ∫ q, ‖transform q (y * I)‖ ∂P := by
    rw [integral_congr_ae hn, integral_complex_ofReal, norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h2 := h.integral_eventCorr ha univ (y * I)
  rw [Measure.restrict_univ] at h2
  have h3 (t : ℝ) : eventCorr P univ t = Real.exp (-(a * t ^ 2) / 2) := by
    rw [eventCorr, Measure.restrict_univ, h.integral_corr ha]
  simp only [h3] at h2
  rw [integral_gauss ha] at h2
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral hi.norm
    (ae_of_all _ fun _ => norm_nonneg _)).trans ?_)
  rw [← h1, ← h2, norm_mul, norm_exp]
  refine le_of_eq ?_
  congr 2
  have : ((y : ℂ) * I) ^ 2 / (2 * a) = ((-(y ^ 2 / (2 * a)) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]
    push_cast
    ring
  rw [this, ofReal_re]

theorem differentiable_transform (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) :
    Differentiable ℂ fun z => ∫ q in E, transform q z ∂P := by
  have h1 : (fun z => ∫ q in E, transform q z ∂P) = laplace (eventCorr P E) :=
    funext fun z => (h.integral_eventCorr ha E z).symm
  rw [h1]
  refine differentiable_laplace (measurable_eventCorr E) (eventCorr_nonneg h E) fun x => ?_
  refine (integrable_gauss ha x).mono' ((measurable_eventCorr E).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (eventCorr_nonneg h E t) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (eventCorr_le h ha E t) (Real.exp_nonneg _)

/-- The transform on every event is a multiple of the same Gaussian function. -/
theorem setIntegral_transform (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) (z : ℂ) :
    ∫ q in E, transform q z ∂P = exp (z ^ 2 / (2 * a)) * ∫ q in E, transform q 0 ∂P := by
  let D (w : ℂ) : ℂ := exp (w ^ 2 / (2 * a)) * ∫ q in E, transform q (w * I) ∂P
  have hd : Differentiable ℂ D := (by fun_prop : Differentiable ℂ fun w : ℂ =>
    exp (w ^ 2 / (2 * a))).mul ((differentiable_transform h ha E).comp (by fun_prop))
  have h2 : (0 : ℝ) < 2 * a := by positivity
  have hre (w : ℂ) : (w ^ 2 / (2 * a)).re = (w.re ^ 2 - w.im ^ 2) / (2 * a) := by
    rw [show (2 * a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, sq, mul_re]
    ring
  have hc := constant_of_hardy hd (b := 1 / (2 * a)) (C := ‖gaussMass a‖) (by positivity)
    (fun y => by
      simp only [D, norm_mul, norm_exp]
      refine (mul_le_mul_of_nonneg_left (norm_transform_I_le h ha E y)
        (Real.exp_nonneg _)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add, hre]
      simp)
    (fun w => by
      simp only [D, norm_mul, norm_exp]
      refine (mul_le_mul_of_nonneg_left (norm_transform_le h ha E (w * I))
        (Real.exp_nonneg _)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add, hre]
      congr 2
      simp
      ring) (-z * I) 0
  simp only [D] at hc
  have h3 : -z * I * I = z := by rw [mul_assoc, I_mul_I]; ring
  have h4 : (-z * I) ^ 2 / (2 * a) = -(z ^ 2 / (2 * a)) := by rw [mul_pow, I_sq]; ring
  rw [h3, h4, exp_neg] at hc
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    exp_zero, one_mul] at hc
  rw [← hc, mul_inv_cancel_left₀ (exp_ne_zero _)]

/-- Equation (3) of the page. -/
theorem IsOrbitLaw.rigid (h : IsOrbitLaw a P) (ha : 0 < a) :
    ∀ᵐ q ∂P, ∃ L : ℝ, ∀ s, q s = Real.exp (s * L - a * s ^ 2) := by
  have h1 (z : ℂ) : ∀ᵐ q ∂P, transform q z = exp (z ^ 2 / (2 * a)) * transform q 0 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (h.integrable_transform ha z)
      ((h.integrable_transform ha 0).const_mul _) fun E _ _ => ?_
    rw [setIntegral_transform h ha, integral_const_mul]
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have h2 := (ae_ball_iff hS).mpr fun z _ => h1 z
  filter_upwards [h2, h.pos, h.start, h.ae_integrable_square ha, h.ae_integrable_exp ha]
    with q hq hp h0 hi he
  have hE : (energy q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy_pos hp hi).ne'
  have hl : Continuous (laplace q) :=
    (differentiable_laplace q.continuous.measurable (fun t => (hp t).le) he).continuous
  have h3 : (fun z => transform q z) = fun z => exp (z ^ 2 / (2 * a)) * transform q 0 := by
    refine Continuous.ext_on hd ?_ (by fun_prop) fun z hz => hq z hz
    unfold transform
    fun_prop
  refine exists_eq_exp q.continuous hp h0 ha he fun z => ?_
  have h4 := congrFun h3 z
  simp only [transform, neg_zero, laplace_zero] at h4
  rw [← mul_div_assoc, div_left_inj₀ hE, ← sq] at h4
  exact h4

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
