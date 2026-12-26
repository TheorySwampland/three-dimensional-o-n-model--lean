module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Reading
import Mathlib.Tactic.FunProp

/-! Bayes' formula for nonnegative tests of a table and a direct reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

theorem measurable_weight (μ : Measure E) [IsProbabilityMeasure μ] (σ : ℝ) :
    Measurable fun u : E × E =>
      ENNReal.ofReal (Heat.pdf σ u.1 u.2 / density μ id σ u.2) :=
  ((continuous_pdf σ).measurable.div
    ((continuous_density μ measurable_id σ).measurable.comp measurable_snd)).ennreal_ofReal

theorem measurable_post_weight (μ : Measure E) [IsProbabilityMeasure μ]
    (σ : ℝ) (z : E) :
    Measurable fun x => ENNReal.ofReal (Heat.pdf σ x z / density μ id σ z) := by
  have h := (measurable_weight μ σ).comp (measurable_prodMk_right (y := z))
  exact h

theorem direct_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    direct μ σ = (μ.prod (observed μ id σ)).withDensity
      (fun u => ENNReal.ofReal (Heat.pdf σ u.1 u.2 / density μ id σ u.2)) := by
  have hd := (continuous_density μ measurable_id σ).measurable.ennreal_ofReal
  erw [direct, joint_density μ measurable_id hσ, observed_density μ measurable_id hσ,
    prod_withDensity_right hd, ← withDensity_mul _ (hd.comp measurable_snd)
      (measurable_weight μ σ)]
  refine withDensity_congr_ae (ae_of_all _ fun u => ?_)
  have hp := density_pos μ measurable_id hσ u.2
  simp only [Pi.mul_apply, Function.comp_apply, id_eq, ← ENNReal.ofReal_mul hp.le,
    mul_div_cancel₀ _ hp.ne']

theorem lintegral_direct (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ)
    {F : E × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u ∂direct μ σ) =
      ∫⁻ z, ∫⁻ x, F (x, z) ∂post μ id σ z ∂observed μ id σ := by
  have := probability_observed μ measurable_id σ
  have hm := measurable_weight μ σ
  rw [direct_withDensity μ hσ, lintegral_withDensity_eq_lintegral_mul _ hm hF,
    lintegral_prod_symm' _ (hm.mul hF)]
  refine lintegral_congr fun z => ?_
  dsimp only [post, id_eq]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_post_weight μ σ z)
    (g := fun x => F (x, z)) (hF.comp measurable_prodMk_right)]
  rfl

theorem measurable_lintegral_post {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure E) [IsProbabilityMeasure μ] (σ : ℝ) {Z : Ω → E} (hZ : Measurable Z)
    {F : E × Ω → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun u => ∫⁻ x, F (x, u) ∂post μ id σ (Z u)) := by
  have hh := (measurable_weight μ σ).comp
    ((measurable_fst (α := E)).prodMk (hZ.comp measurable_snd))
  have hm := (hh.mul hF).lintegral_prod_left' (μ := μ)
  convert hm using 1
  funext u
  dsimp only [post, id_eq]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_post_weight μ σ (Z u))
    (g := fun x => F (x, u)) (hF.comp measurable_prodMk_right)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
