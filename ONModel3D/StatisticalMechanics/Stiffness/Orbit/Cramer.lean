module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Quadratic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! A probability law whose symmetrization is Gaussian is Gaussian. A continuous
positive path with this property is the exponential of a quadratic polynomial,
continuity/orbit-score.md, end of section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal


/-- The self-dual case of Cramér's decomposition theorem. -/
theorem eq_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ≥0}
    (hi : ∀ x : ℝ, Integrable (fun s => Real.exp (x * s)) μ)
    (hs : ∀ z, complexMGF id μ z * complexMGF id μ (-z) = exp (v * z ^ 2)) :
    μ = gaussianReal (∫ s, s ∂μ) v := by
  have hu : integrableExpSet id μ = univ := eq_univ_of_forall hi
  have hmem (z : ℂ) : z.re ∈ interior (integrableExpSet id μ) := by simp [hu]
  have hd (z : ℂ) := hasDerivAt_complexMGF (hmem z)
  have hm : Integrable (fun s : ℝ => s) μ := by
    simpa using integrable_pow_of_mem_interior_integrableExpSet (X := id) (μ := μ) (by simp [hu]) 1
  set m := ∫ s, s ∂μ with hmdef
  have h0 : complexMGF id μ 0 = 1 := by simp [complexMGF]
  have hjensen (x : ℝ) : Real.exp (x * m) ≤ mgf id μ x := by
    have hl : Integrable (fun s => x * (s - m)) μ := (hm.sub (integrable_const m)).const_mul x
    have h1 : ∫ s, Real.exp (x * m) * (1 + x * (s - m)) ∂μ = Real.exp (x * m) := by
      rw [integral_const_mul, integral_add (integrable_const _) hl, integral_const_mul,
        integral_sub hm (integrable_const _)]
      simp [← hmdef]
    rw [← h1]
    refine integral_mono (((integrable_const _).add hl).const_mul _) (hi x) fun s => ?_
    calc Real.exp (x * m) * (1 + x * (s - m))
        ≤ Real.exp (x * m) * Real.exp (x * (s - m)) := by
          gcongr
          linarith [Real.add_one_le_exp (x * (s - m))]
      _ = Real.exp (x * id s) := by rw [← Real.exp_add]; congr 1; simp only [id]; ring
  have hreal (x : ℝ) : mgf id μ x * mgf id μ (-x) = Real.exp (v * x ^ 2) := by
    have h := hs x
    rw [← ofReal_neg, complexMGF_ofReal, complexMGF_ofReal] at h
    exact_mod_cast h
  have hb (z : ℂ) : ‖complexMGF id μ z‖ ≤ Real.exp (v * z.re ^ 2 + |m| * |z.re|) := by
    refine norm_complexMGF_le_mgf.trans ?_
    have h1 : mgf id μ z.re * Real.exp (-z.re * m) ≤ Real.exp (v * z.re ^ 2) := by
      rw [← hreal]
      exact mul_le_mul_of_nonneg_left (hjensen _) mgf_nonneg
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have := le_abs_self (z.re * m)
    rw [abs_mul] at this
    linarith
  refine Measure.ext_of_complexMGF_id_eq (funext fun z => ?_)
  rw [complexMGF_id_gaussianReal, eq_exp_quadratic (fun z => (hd z).differentiableAt) v.coe_nonneg
    (abs_nonneg m) h0 hs hb z, (hd 0).deriv]
  have hmc : ∫ s, (s : ℂ) ∂μ = (m : ℂ) := integral_ofReal
  simp only [id, zero_mul, exp_zero, mul_one, hmc]
  congr 1
  ring

/-- A positive path with Gaussian autocorrelation is a shifted Gaussian. -/
theorem exists_eq_exp {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ s, 0 < f s) (h0 : f 0 = 1)
    {a : ℝ} (ha : 0 < a) (hi : ∀ x : ℝ, Integrable fun s => f s * Real.exp (x * s))
    (hs : ∀ z : ℂ, (∫ s : ℝ, (f s : ℂ) * exp (z * s)) * (∫ s : ℝ, (f s : ℂ) * exp (-z * s)) =
      exp (z ^ 2 / (2 * a)) * (∫ s, f s : ℝ) ^ 2) :
    ∃ L : ℝ, ∀ s, f s = Real.exp (s * L - a * s ^ 2) := by
  have hint : Integrable f := by simpa using hi 0
  set Z := ∫ s, f s with hZ
  have hZp : 0 < Z := integral_pos_of_integrable_nonneg_ne_zero hf hint (fun s => (hp s).le)
    (hp 0).ne'
  let μ : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (f s / Z)
  have hmeas : Measurable fun s => ENNReal.ofReal (f s / Z) :=
    (hf.div_const Z).measurable.ennreal_ofReal
  have hnn (s : ℝ) : 0 ≤ f s / Z := (div_pos (hp s) hZp).le
  have : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z) (ae_of_all _ hnn),
      integral_div, div_self hZp.ne', ENNReal.ofReal_one]⟩
  have hmgf (z : ℂ) : complexMGF id μ z = (∫ s : ℝ, (f s : ℂ) * exp (z * s)) / Z := by
    rw [complexMGF, integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [ENNReal.toReal_ofReal (hnn s), id, real_smul, ofReal_div]
    ring
  let v : ℝ≥0 := ⟨1 / (2 * a), by positivity⟩
  have hv : v ≠ 0 := by
    refine fun h => (one_div_pos.mpr (mul_pos two_pos ha)).ne' ?_
    exact congrArg NNReal.toReal h
  have hG := eq_gaussianReal (μ := μ) (v := v) (fun x => by
    rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ((hi x).div_const Z).congr (ae_of_all _ fun s => ?_)
    simp only [ENNReal.toReal_ofReal (hnn s), smul_eq_mul]
    ring) (fun z => by
    have hZc : (Z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hZp.ne'
    have : ((v : ℝ) : ℂ) = 1 / (2 * a) := by
      rw [show (v : ℝ) = 1 / (2 * a) from rfl]
      push_cast
      rfl
    rw [hmgf, hmgf, div_mul_div_comm, hs, ← sq, mul_div_assoc,
      div_self (pow_ne_zero 2 hZc), mul_one, this]
    congr 1
    ring)
  set m := ∫ s, s ∂μ
  rw [gaussianReal_of_var_ne_zero m hv, withDensity_eq_iff_of_sigmaFinite hmeas.aemeasurable
    (measurable_gaussianPDF m v).aemeasurable] at hG
  have hcg : Continuous (gaussianPDFReal m v) := by unfold gaussianPDFReal; fun_prop
  have heq : (fun s => f s / Z) = gaussianPDFReal m v := by
    refine (hf.div_const Z).ae_eq_iff_eq volume hcg |>.mp ?_
    filter_upwards [hG] with s h
    rw [gaussianPDF] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn s) (gaussianPDFReal_nonneg m v s)).mp h
  refine ⟨2 * a * m, fun s => ?_⟩
  have h1 := congrFun heq s
  have h2 := congrFun heq 0
  have hvr : (v : ℝ) = 1 / (2 * a) := rfl
  simp only [gaussianPDFReal, h0, hvr] at h1 h2
  have h3 : f s = (f s / Z) / (1 / Z) := by field_simp
  rw [h3, h1, h2, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
