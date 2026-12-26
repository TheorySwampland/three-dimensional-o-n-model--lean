module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Gaussian
import Mathlib.Tactic.FunProp

/-! Density of a Gaussian observation and of the joint law with the original sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {σ : ℝ}
    {μ : Measure Ω} {W : Ω → ι → ℝ}

theorem measurable_pdf (hW : Measurable W) (σ : ℝ) :
    Measurable (fun u : Ω × (ι → ℝ) => pdf σ (W u.1) u.2) := by
  have h := (continuous_pdf (ι := ι) σ).measurable.comp
    ((hW.comp (measurable_fst (β := ι → ℝ))).prodMk measurable_snd)
  exact h

theorem measurable_pdf_left (hW : Measurable W) (σ : ℝ) (z : ι → ℝ) :
    Measurable (fun ω => pdf σ (W ω) z) := by
  have h := (continuous_pdf (ι := ι) σ).measurable.comp (hW.prodMk (measurable_const (a := z)))
  exact h

theorem integrable_pdf_left (μ : Measure Ω) [IsFiniteMeasure μ] (hW : Measurable W)
    (σ : ℝ) (z : ι → ℝ) : Integrable (fun ω => pdf σ (W ω) z) μ := by
  refine (integrable_const (pdf σ (0 : ι → ℝ) 0)).mono'
    (measurable_pdf_left hW σ z).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (pdf_nonneg _ _ _)]
  exact pdf_le _ _ _

theorem density_pos (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (hσ : 0 < σ) (z : ι → ℝ) : 0 < density μ W σ z := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => pdf_nonneg _ _ _)
    (integrable_pdf_left μ hW σ z)).mpr ?_
  rw [show Function.support (fun ω => pdf σ (W ω) z) = Set.univ from
    eq_univ_of_forall fun _ => (pdf_pos hσ _ _).ne', measure_univ]
  exact zero_lt_one

theorem continuous_density (μ : Measure Ω) [IsFiniteMeasure μ] (hW : Measurable W)
    (σ : ℝ) : Continuous (density μ W σ) := by
  refine continuous_of_dominated (bound := fun _ => pdf σ (0 : ι → ℝ) 0)
    (fun z => (measurable_pdf_left hW σ z).aestronglyMeasurable)
    (fun z => ae_of_all _ fun ω => ?_) (integrable_const _)
    (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_of_nonneg (pdf_nonneg _ _ _)]
    exact pdf_le _ _ _
  · have h := (continuous_pdf (ι := ι) σ).comp ((continuous_const (y := W ω)).prodMk continuous_id)
    exact h

theorem joint_density (μ : Measure Ω) (hW : Measurable W) (hσ : 0 < σ) :
    (μ.prod (noise ι)).map (fun u => (u.1, read W σ u)) =
      (μ.prod volume).withDensity (fun u => ENNReal.ofReal (pdf σ (W u.1) u.2)) := by
  ext s hs
  have h := measurable_fst.prodMk (measurable_read hW σ)
  rw [Measure.map_apply h hs, Measure.prod_apply (h hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _
      (((measurable_pdf hW σ).ennreal_ofReal.indicator hs).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  have hm : MeasurableSet (Prod.mk ω ⁻¹' s) := measurable_prodMk_left hs
  change noise ι ((fun g => W ω + σ • g) ⁻¹' (Prod.mk ω ⁻¹' s)) = _
  rw [← Measure.map_apply (by fun_prop) hm, noise_density hσ,
    withDensity_apply _ hm, ← lintegral_indicator hm]
  exact lintegral_congr fun z => by simp only [indicator]; rfl

theorem observed_density (μ : Measure Ω) [IsFiniteMeasure μ] (hW : Measurable W)
    (hσ : 0 < σ) :
    observed μ W σ = volume.withDensity (fun z => ENNReal.ofReal (density μ W σ z)) := by
  ext s hs
  have h := measurable_read hW σ
  rw [observed, Measure.map_apply h hs, Measure.prod_apply (h hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ ω, ∫⁻ z in s, ENNReal.ofReal (pdf σ (W ω) z) ∂volume ∂μ := by
      refine lintegral_congr fun ω => ?_
      change noise ι ((fun g => W ω + σ • g) ⁻¹' s) = _
      rw [← Measure.map_apply (by fun_prop) hs, noise_density hσ, withDensity_apply _ hs]
    _ = _ := by
      rw [lintegral_lintegral_swap (f := fun ω z => ENNReal.ofReal (pdf σ (W ω) z))
        (measurable_pdf hW σ).ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun z => ?_
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_pdf_left μ hW σ z)
         (ae_of_all _ fun _ => pdf_nonneg _ _ _)).symm

theorem observed_ac (μ : Measure Ω) [IsFiniteMeasure μ] (hW : Measurable W)
    (hσ : 0 < σ) : observed μ W σ ≪ volume := by
  rw [observed_density μ hW hσ]
  exact withDensity_absolutelyContinuous _ _

theorem post_ac (μ : Measure Ω) (W : Ω → ι → ℝ) (σ : ℝ) (z : ι → ℝ) :
    post μ W σ z ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem probability_post (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (hσ : 0 < σ) (z : ι → ℝ) : IsProbabilityMeasure (post μ W σ z) := by
  constructor
  rw [post, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_pdf_left μ hW σ z).div_const _)
      (ae_of_all _ fun _ => div_nonneg (pdf_nonneg _ _ _) (density_pos μ hW hσ z).le),
    integral_div]
  change ENNReal.ofReal (density μ W σ z / density μ W σ z) = _
  rw [div_self (density_pos μ hW hσ z).ne', ENNReal.ofReal_one]

theorem integral_post (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (hσ : 0 < σ) (z : ι → ℝ) (f : Ω → ℝ) :
    (∫ ω, f ω ∂post μ W σ z) =
      (∫ ω, f ω * pdf σ (W ω) z ∂μ) / density μ W σ z := by
  rw [post, integral_withDensity_eq_integral_toReal_smul
    (f := fun ω => ENNReal.ofReal (pdf σ (W ω) z / density μ W σ z))
    (by have := measurable_pdf_left hW σ z; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (pdf_nonneg _ _ _) (density_pos μ hW hσ z).le),
    smul_eq_mul, mul_comm, mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
