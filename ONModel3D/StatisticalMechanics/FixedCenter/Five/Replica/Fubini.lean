module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Signal

/-! Disintegration of the full experiment at fixed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

theorem measurable_stackFactor_fixed (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) :
    Measurable fun x => ENNReal.ofReal (stackFactor μ b σ A x) := by
  have h := (continuous_stackFactor μ b hσ).measurable.ennreal_ofReal.comp
    (measurable_prodMk_right (y := A))
  exact h

theorem lintegral_law (b : κ → Bool) (hσ : 0 < σ) {F : Sample κ ι → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ u, F u ∂law μ b σ) =
      ∫⁻ A, ∫⁻ x, F (x, A) ∂conditional μ b σ A ∂signal μ σ := by
  have := probability_signal μ hσ
  have hm := (continuous_stackFactor μ b hσ).measurable.ennreal_ofReal
  rw [law_eq_stackFactor μ b hσ, lintegral_withDensity_eq_lintegral_mul _ hm hF,
    lintegral_prod_symm' _ (hm.mul hF)]
  refine lintegral_congr fun A => ?_
  have hA := measurable_stackFactor_fixed μ b hσ A
  rw [conditional_withDensity μ b hσ A, lintegral_withDensity_eq_lintegral_mul _ hA
    (g := fun x => F (x, A)) (hF.comp measurable_prodMk_right)]
  rfl

theorem probability_law (μ : Measure E) [IsProbabilityMeasure μ] (b : κ → Bool)
    (hσ : 0 < σ) : IsProbabilityMeasure (law μ b σ) := by
  have := probability_signal μ hσ
  have hcond (A : Signal ι) := probability_conditional μ b hσ A
  constructor
  rw [← lintegral_one, lintegral_law b hσ measurable_const]
  simp only [lintegral_one, measure_univ]

theorem integral_law (b : κ → Bool) (hσ : 0 < σ) {F : Sample κ ι → ℝ}
    (hF : Integrable F (law μ b σ)) :
    (∫ u, F u ∂law μ b σ) =
      ∫ A, ∫ x, F (x, A) ∂conditional μ b σ A ∂signal μ σ := by
  have := probability_signal μ hσ
  have hm := (continuous_stackFactor μ b hσ).measurable.ennreal_ofReal
  rw [law_eq_stackFactor μ b hσ, integrable_withDensity_iff hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hF
  rw [law_eq_stackFactor μ b hσ, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, mul_comm _ (F _)]
  rw [integral_prod_symm _ hF]
  refine integral_congr_ae (ae_of_all _ fun A => ?_)
  have hA := measurable_stackFactor_fixed μ b hσ A
  dsimp only
  rw [conditional_withDensity μ b hσ A, integral_withDensity_eq_integral_toReal_smul hA
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, mul_comm _ (F _)]

theorem integrable_conditional_ae (b : κ → Bool) (hσ : 0 < σ) {F : Sample κ ι → ℝ}
    (hF : Integrable F (law μ b σ)) :
    ∀ᵐ A ∂signal μ σ, Integrable (fun x => F (x, A)) (conditional μ b σ A) := by
  have := probability_signal μ hσ
  have hm := (continuous_stackFactor μ b hσ).measurable.ennreal_ofReal
  rw [law_eq_stackFactor μ b hσ, integrable_withDensity_iff hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hF
  filter_upwards [hF.prod_left_ae] with A hA
  rw [conditional_withDensity μ b hσ A,
    integrable_withDensity_iff (measurable_stackFactor_fixed μ b hσ A)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact hA

theorem integrable_integral_conditional (b : κ → Bool) (hσ : 0 < σ) {F : Sample κ ι → ℝ}
    (hF : Integrable F (law μ b σ)) :
    Integrable (fun A => ∫ x, F (x, A) ∂conditional μ b σ A) (signal μ σ) := by
  have := probability_signal μ hσ
  have hm := (continuous_stackFactor μ b hσ).measurable.ennreal_ofReal
  rw [law_eq_stackFactor μ b hσ, integrable_withDensity_iff hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hF
  refine hF.integral_prod_right.congr ?_
  filter_upwards with A
  rw [conditional_withDensity μ b hσ A,
    integral_withDensity_eq_integral_toReal_smul (measurable_stackFactor_fixed μ b hσ A)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, mul_comm _ (F _)]

theorem map_signal (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    (law μ b σ).map Prod.snd = signal μ σ := by
  have hcond (A : Signal ι) := probability_conditional μ b hσ A
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF measurable_snd,
    lintegral_law b hσ (F := fun u => F u.2) (hF.comp measurable_snd)]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
