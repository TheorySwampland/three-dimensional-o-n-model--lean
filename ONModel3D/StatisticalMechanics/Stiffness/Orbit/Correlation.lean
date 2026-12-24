module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Decay

/-! The mean of the normalized autocorrelation under an orbit law equals the mean
of the path, a Gaussian function of the displacement, continuity/orbit-score.md,
section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped ENNReal

variable {a : ℝ} {P : Measure Path} [IsProbabilityMeasure P]


theorem integrable_shift_mul {q : Path} (hi : Integrable fun s => q s ^ 2) (t : ℝ) :
    Integrable fun s => q s * q (s + t) := by
  refine (hi.add (hi.comp_add_right t)).mono'
    (by fun_prop : Continuous fun s => q s * q (s + t)).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_le]
  change -(q s ^ 2 + q (s + t) ^ 2) ≤ _ ∧ _ ≤ q s ^ 2 + q (s + t) ^ 2
  constructor <;> nlinarith [sq_nonneg (q s + q (s + t)), sq_nonneg (q s - q (s + t))]

theorem measurable_corr : Measurable fun p : Path × ℝ => corr p.1 p.2 := by
  have h : Measurable fun r : (Path × ℝ) × ℝ => r.1.1 r.2 * r.1.1 (r.2 + r.1.2) :=
    (measurable_path.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (measurable_path.comp (measurable_fst.fst.prodMk (measurable_snd.add measurable_fst.snd)))
  exact (StronglyMeasurable.integral_prod_right' h.stronglyMeasurable).measurable.div
    (measurable_energy.comp measurable_fst)

theorem measurable_corr_left (t : ℝ) : Measurable fun q : Path => corr q t :=
  measurable_corr.comp (measurable_id.prodMk measurable_const)

theorem corr_nonneg {q : Path} (hp : ∀ t, 0 < q t) (t : ℝ) : 0 ≤ corr q t :=
  div_nonneg (integral_nonneg fun s => (mul_pos (hp s) (hp _)).le)
    (integral_nonneg fun _ => sq_nonneg _)

/-- The mean autocorrelation. -/
theorem IsOrbitLaw.lintegral_corr (h : IsOrbitLaw a P) (ha : 0 < a) (t : ℝ) :
    ∫⁻ q, ENNReal.ofReal (corr q t) ∂P = ENNReal.ofReal (Real.exp (-(a * t ^ 2) / 2)) := by
  let Ψ (s : ℝ) (p : Path) : ℝ := p t * p (-s) ^ 2 / energy p
  have hE : Measurable fun r : Path × ℝ => energy r.1 := measurable_energy.comp measurable_fst
  have hΨ : Measurable fun r : Path × ℝ => ENNReal.ofReal (Ψ r.2 r.1) :=
    ((((ContinuousMap.measurable_eval t).comp measurable_fst).mul
      ((measurable_path.comp (measurable_fst.prodMk measurable_snd.neg)).pow_const 2)).div
        hE).ennreal_ofReal
  have hK : Measurable fun r : Path × ℝ => ENNReal.ofReal (r.1 r.2 * r.1 (r.2 + t) / energy r.1) :=
    ((measurable_path.mul (measurable_path.comp
      (measurable_fst.prodMk (measurable_snd.add_const t)))).div hE).ennreal_ofReal
  have h1 : ∫⁻ q, ENNReal.ofReal (corr q t) ∂P =
      ∫⁻ q, (∫⁻ s, ENNReal.ofReal (q s * q (s + t) / energy q)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.pos, h.ae_integrable_square ha] with q hp hi
    rw [corr, ← integral_div, ofReal_integral_eq_lintegral_ofReal
      ((integrable_shift_mul hi t).div_const _)
      (ae_of_all _ fun s => div_nonneg (mul_pos (hp s) (hp _)).le (energy_pos hp hi).le)]
  have h2 (s : ℝ) : ∫⁻ q, ENNReal.ofReal (q s * q (s + t) / energy q) ∂P =
      ∫⁻ q, ENNReal.ofReal (Ψ s q) ∂P := by
    rw [← h.lintegral_rebase s (Ψ := fun q => ENNReal.ofReal (Ψ s q))
      (hΨ.comp (measurable_id.prodMk measurable_const))]
    refine lintegral_congr_ae ?_
    filter_upwards [h.pos, h.start, h.ae_integrable_square ha] with q hp h0 hi
    have h3 := (hp s).ne'
    have h4 := (energy_pos hp hi).ne'
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [Ψ, energy_rebase]
    simp only [rebase, ContinuousMap.coe_mk, add_neg_cancel, h0]
    field_simp
  rw [h1, lintegral_lintegral_swap hK.aemeasurable]
  simp only [h2]
  rw [← lintegral_lintegral_swap hΨ.aemeasurable, ← h.lintegral_eval t]
  refine lintegral_congr_ae ?_
  filter_upwards [h.pos, h.ae_integrable_square ha] with q hp hi
  have h4 := (energy_pos hp hi).ne'
  simp only [Ψ]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi.comp_neg.const_mul _).div_const _)
    (ae_of_all _ fun s => div_nonneg (mul_nonneg (hp t).le (sq_nonneg _)) (energy_pos hp hi).le),
    integral_div, integral_const_mul, integral_neg_eq_self (fun s => q s ^ 2) volume]
  change ENNReal.ofReal (q t * energy q / energy q) = _
  rw [mul_div_cancel_right₀ _ h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
