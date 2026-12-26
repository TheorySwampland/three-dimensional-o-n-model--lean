module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Density
import Mathlib.Tactic.FunProp

/-! Bayes' formula for Gaussian readings. Both orders of integration refer to
the same joint measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {σ : ℝ}
    {μ : Measure Ω} {W : Ω → ι → ℝ}

theorem integrable_posterior_density (μ : Measure Ω) (hW : Measurable W) (hσ : 0 < σ)
    {f : Ω × (ι → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun u => f (u.1, read W σ u)) (μ.prod (noise ι))) :
    Integrable (fun u => f u * pdf σ (W u.1) u.2) (μ.prod volume) := by
  have h := measurable_fst.prodMk (measurable_read hW σ)
  have h' := (integrable_map_measure hf.aestronglyMeasurable h.aemeasurable).mpr hi
  rw [joint_density μ hW hσ, integrable_withDensity_iff
    (measurable_pdf hW σ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h'
  simpa only [ENNReal.toReal_ofReal (pdf_nonneg _ _ _)] using h'

variable [IsProbabilityMeasure μ]

private theorem post_mul_density (hW : Measurable W) (hσ : 0 < σ) (z : ι → ℝ) (f : Ω → ℝ) :
    (∫ ω, f ω ∂post μ W σ z) * density μ W σ z =
      (∫ ω, f ω * pdf σ (W ω) z ∂μ) := by
  rw [integral_post μ hW hσ, div_mul_cancel₀ _ (density_pos μ hW hσ z).ne']

theorem integrable_integral_post (hW : Measurable W) (hσ : 0 < σ)
    {f : Ω × (ι → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun u => f (u.1, read W σ u)) (μ.prod (noise ι))) :
    Integrable (fun z => ∫ ω, f (ω, z) ∂post μ W σ z) (observed μ W σ) := by
  have hd := (continuous_density μ hW σ).measurable
  rw [observed_density μ hW hσ, integrable_withDensity_iff hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos μ hW hσ _).le, post_mul_density hW hσ]
  exact (integrable_posterior_density μ hW hσ hf hi).integral_prod_right

theorem integral_read_eq_integral_post (hW : Measurable W) (hσ : 0 < σ)
    {f : Ω × (ι → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun u => f (u.1, read W σ u)) (μ.prod (noise ι))) :
    (∫ u, f (u.1, read W σ u) ∂μ.prod (noise ι)) =
      ∫ z, ∫ ω, f (ω, z) ∂post μ W σ z ∂observed μ W σ := by
  have h := measurable_fst.prodMk (measurable_read hW σ)
  have hd := (continuous_density μ hW σ).measurable
  rw [← integral_map h.aemeasurable hf.aestronglyMeasurable, joint_density μ hW hσ,
    integral_withDensity_eq_integral_toReal_smul (measurable_pdf hW σ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    observed_density μ hW hσ, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_nonneg _ _ _),
    ENNReal.toReal_ofReal (density_pos μ hW hσ _).le, smul_eq_mul, mul_comm (pdf _ _ _),
    mul_comm (density _ _ _ _), post_mul_density hW hσ]
  exact integral_prod_symm _ (integrable_posterior_density μ hW hσ hf hi)

theorem integrable_post_mean (hW : Measurable W) (hσ : 0 < σ)
    {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun z => ∫ ω, f ω ∂post μ W σ z) (observed μ W σ) :=
  integrable_integral_post hW hσ (hf.comp measurable_fst) (hi.comp_fst (noise ι))

theorem integral_post_mean (hW : Measurable W) (hσ : 0 < σ)
    {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    (∫ z, ∫ ω, f ω ∂post μ W σ z ∂observed μ W σ) = ∫ ω, f ω ∂μ := by
  have h := integral_read_eq_integral_post hW hσ (hf.comp measurable_fst)
    (hi.comp_fst (noise ι))
  simpa only [Function.comp_apply, integral_fun_fst, probReal_univ, one_smul] using h.symm

theorem integrable_post (hW : Measurable W) (hσ : 0 < σ) (z : ι → ℝ)
    {f : Ω → ℝ} (hi : Integrable f μ) : Integrable f (post μ W σ z) := by
  have hm : Measurable (fun ω => pdf σ (W ω) z / density μ W σ z) := by
    have := measurable_pdf_left hW σ z
    fun_prop
  have hd := (density_pos μ hW hσ z).le
  rw [post, integrable_withDensity_iff hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (pdf_nonneg _ _ _) hd)]
  refine hi.mul_bdd (c := pdf σ (0 : ι → ℝ) 0 / density μ W σ z) hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (pdf_nonneg _ _ _) hd)]
  exact div_le_div_of_nonneg_right (pdf_le _ _ _) hd

theorem integrable_post_table (hW : Measurable W) (hσ : 0 < σ) (z : ι → ℝ)
    {f : Ω → ι → ℝ} (hi : Integrable f μ) : Integrable f (post μ W σ z) :=
  Integrable.of_eval fun i => integrable_post hW hσ z (hi.eval i)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {A : X → Ω → ι → ℝ} {Z : X → ι → ℝ}

omit [IsProbabilityMeasure μ] in
theorem continuous_weighted (hA : ∀ t, Measurable (A t))
    (ha : ∀ ω, Continuous fun t => A t ω) (hZ : Continuous Z) (σ : ℝ)
    {f : Ω → ℝ} (hi : Integrable f μ) :
    Continuous fun t => ∫ ω, f ω * pdf σ (A t ω) (Z t) ∂μ := by
  refine continuous_of_dominated
    (fun t => hi.aestronglyMeasurable.mul
      (measurable_pdf_left (hA t) σ (Z t)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun ω => ?_) (hi.norm.mul_const (pdf σ (0 : ι → ℝ) 0))
    (ae_of_all _ fun ω => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (pdf_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (pdf_le _ _ _) (norm_nonneg _)
  · have hc := (continuous_pdf (ι := ι) σ).comp ((ha ω).prodMk hZ)
    exact continuous_const.mul hc

theorem continuous_post_mean (hA : ∀ t, Measurable (A t))
    (ha : ∀ ω, Continuous fun t => A t ω) (hZ : Continuous Z) (hσ : 0 < σ)
    {f : Ω → ℝ} (hi : Integrable f μ) :
    Continuous fun t => ∫ ω, f ω ∂post μ (A t) σ (Z t) := by
  have hd : Continuous fun t => density μ (A t) σ (Z t) := by
    simpa only [one_mul, density] using continuous_weighted hA ha hZ σ
      (integrable_const (μ := μ) (1 : ℝ))
  simp only [integral_post μ (hA _) hσ]
  exact (continuous_weighted hA ha hZ σ hi).div hd
    fun t => (density_pos μ (hA t) hσ (Z t)).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
