module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Correlation
public import Mathlib.Probability.Moments.ComplexMGF

/-! The transform of the autocorrelation, integrated over an arbitrary event, is an
entire function with the two bounds of the critical Hardy theorem,
continuity/orbit-score.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P]


/-- The transform of the normalized autocorrelation of a path. -/
def transform (q : Path) (z : ℂ) : ℂ := laplace q z * laplace q (-z) / energy q

/-- The Gaussian integral at zero momentum. -/
def gaussMass (a : ℝ) : ℂ := (Real.pi / -(-(a / 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ)

theorem integral_gauss (ha : 0 < a) (z : ℂ) :
    ∫ t : ℝ, ((Real.exp (-(a * t ^ 2) / 2) : ℝ) : ℂ) * exp (z * t) =
      gaussMass a * exp (z ^ 2 / (2 * a)) := by
  have h := integral_cexp_quadratic (b := (-(a / 2) : ℝ)) (by simpa using ha) z 0
  have h0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  calc _ = ∫ t : ℝ, exp ((-(a / 2) : ℝ) * (t : ℂ) ^ 2 + z * t + 0) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only
        rw [ofReal_exp, ← exp_add]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [h, gaussMass]
        congr 2
        push_cast
        field_simp
        ring

theorem integrable_corr_prod (h : IsOrbitLaw a P) (ha : 0 < a) (z : ℂ) :
    Integrable (fun r : Path × ℝ => (corr r.1 r.2 : ℂ) * exp (z * r.2)) (P.prod volume) := by
  have hm : Measurable fun r : Path × ℝ => ENNReal.ofReal (corr r.1 r.2) *
      ENNReal.ofReal (Real.exp (z.re * r.2)) :=
    measurable_corr.ennreal_ofReal.mul (by fun_prop)
  have hq : ∀ᵐ r ∂P.prod (volume : Measure ℝ), 0 ≤ corr r.1 r.2 :=
    Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_corr) |>.mpr
      (h.pos.mono fun q hp => ae_of_all _ (corr_nonneg hp))
  refine ⟨((measurable_ofReal.comp measurable_corr).mul (by fun_prop)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have h1 : ∫⁻ r, ENNReal.ofReal ‖(corr r.1 r.2 : ℂ) * exp (z * r.2)‖ ∂P.prod volume =
      ∫⁻ r, ENNReal.ofReal (corr r.1 r.2) * ENNReal.ofReal (Real.exp (z.re * r.2))
        ∂P.prod volume := by
    refine lintegral_congr_ae (hq.mono fun r hr => ?_)
    simp only
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr, norm_exp, ENNReal.ofReal_mul hr]
    simp
  rw [h1, lintegral_prod_symm _ hm.aemeasurable]
  have h2 (t : ℝ) : ∫⁻ q, ENNReal.ofReal (corr q t) * ENNReal.ofReal (Real.exp (z.re * t)) ∂P =
      ENNReal.ofReal (Real.exp (-(a * t ^ 2) / 2) * Real.exp (z.re * t)) := by
    rw [lintegral_mul_const _ (measurable_corr_left t).ennreal_ofReal, h.lintegral_corr ha,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gauss ha z.re)
    (ae_of_all _ fun s => by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The mean correlation on an event. -/
def eventCorr (P : Measure Path) (E : Set Path) (t : ℝ) : ℝ := ∫ q in E, corr q t ∂P

theorem IsOrbitLaw.integrable_corr (h : IsOrbitLaw a P) (ha : 0 < a) (t : ℝ) :
    Integrable (fun q : Path => corr q t) P := by
  refine ⟨(measurable_corr_left t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (h.pos.mono fun q hp => corr_nonneg hp t), h.lintegral_corr ha]
  exact ENNReal.ofReal_lt_top

theorem IsOrbitLaw.integral_corr (h : IsOrbitLaw a P) (ha : 0 < a) (t : ℝ) :
    ∫ q, corr q t ∂P = Real.exp (-(a * t ^ 2) / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (h.pos.mono fun q hp => corr_nonneg hp t)
    (h.integrable_corr ha t).aestronglyMeasurable, h.lintegral_corr ha,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

omit [IsProbabilityMeasure P] in
theorem eventCorr_nonneg (h : IsOrbitLaw a P) (E : Set Path) (t : ℝ) : 0 ≤ eventCorr P E t :=
  integral_nonneg_of_ae ((ae_restrict_of_ae h.pos).mono fun _ hp => corr_nonneg hp t)

theorem eventCorr_le (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) (t : ℝ) :
    eventCorr P E t ≤ Real.exp (-(a * t ^ 2) / 2) := by
  rw [← h.integral_corr ha]
  exact setIntegral_le_integral (h.integrable_corr ha t) (h.pos.mono fun _ hp => corr_nonneg hp t)

theorem measurable_eventCorr (E : Set Path) : Measurable (eventCorr P E) :=
  (StronglyMeasurable.integral_prod_left' (μ := P.restrict E) (f := fun r : Path × ℝ => corr r.1 r.2)
    measurable_corr.stronglyMeasurable).measurable

/-- The transform of the correlation on an event is the mean transform. -/
theorem IsOrbitLaw.integral_eventCorr (h : IsOrbitLaw a P) (ha : 0 < a) (E : Set Path) (z : ℂ) :
    ∫ t, (eventCorr P E t : ℂ) * exp (z * t) = ∫ q in E, transform q z ∂P := by
  have hi : Integrable (fun r : Path × ℝ => (corr r.1 r.2 : ℂ) * exp (z * r.2))
      ((P.restrict E).prod volume) :=
    (integrable_corr_prod h ha z).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have h1 (t : ℝ) : (eventCorr P E t : ℂ) * exp (z * t) =
      ∫ q in E, (corr q t : ℂ) * exp (z * t) ∂P := by
    rw [integral_mul_const, eventCorr]
    congr 1
    exact integral_ofReal.symm
  simp only [h1]
  rw [← integral_integral_swap (f := fun (q : Path) (t : ℝ) => (corr q t : ℂ) * exp (z * t)) hi]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.pos, h.ae_integrable_square ha, h.ae_integrable_exp ha] with q hp h2 h3
  exact integral_corr_exp q.continuous h3 (energy_pos hp h2).ne' z

theorem IsOrbitLaw.integrable_transform (h : IsOrbitLaw a P) (ha : 0 < a) (z : ℂ) :
    Integrable (fun q => transform q z) P := by
  refine (integrable_corr_prod h ha z).integral_prod_left.congr ?_
  filter_upwards [h.pos, h.ae_integrable_square ha, h.ae_integrable_exp ha] with q hp h2 h3
  exact integral_corr_exp q.continuous h3 (energy_pos hp h2).ne' z

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
