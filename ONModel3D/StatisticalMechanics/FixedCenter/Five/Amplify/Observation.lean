module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Forecast
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Pairing

/-! Subtracting the smoothed velocity pairing can be done on the same
probability space as the squared prediction loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Heat (forecast read noise)

variable {V : Type} [Fintype V]
  {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν] {F g : (V → ℝ) → V → ℝ} {σ h : ℝ}

theorem integrable_card {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Finset V} (hB : Measurable B) :
    Integrable (fun w => ((B w).card : ℝ)) μ := by
  have hm := (measurable_of_countable (fun s : Finset V => (s.card : ℝ))).comp hB
  refine Integrable.of_bound hm.aestronglyMeasurable (Fintype.card V) (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr (card_le_univ _)

theorem pairing_difference (hF : ∀ i, Integrable (fun w => F w i) ν)
    (hg : Measurable g) (hg' : ∀ w i, |g w i| ≤ h) (hσ : 0 < σ) :
    (∫ w, ∑ i, F w i * g w i ∂ν) - Replica.pairing ν F g σ =
      ∫ z, ∑ i, F z.1 i * (g z.1 i - forecast ν id g σ (read id σ z) i) ∂ν.prod (noise V) := by
  let r := forecast ν id g σ
  have hr : Measurable r := (Heat.continuous_forecast ν measurable_id hg hg' hσ).measurable
  have hi : Integrable (fun w => ∑ i, F w i * g w i) ν :=
    integrable_finsetSum univ fun i _ =>
      (hF i).mul_bdd ((measurable_pi_apply i).comp hg).aestronglyMeasurable
        (ae_of_all _ fun w => hg' w i)
  have hj : Integrable (fun z => ∑ i, F z.1 i * r (read id σ z) i) (ν.prod (noise V)) :=
    integrable_finsetSum univ fun i _ =>
      ((hF i).comp_fst _).mul_bdd (((measurable_pi_apply i).comp hr).comp
        (Heat.measurable_read measurable_id σ)).aestronglyMeasurable
        (ae_of_all _ fun z => Heat.forecast_bound ν measurable_id hg' hσ (read id σ z) i)
  simp_rw [mul_sub, sum_sub_distrib]
  rw [integral_sub (hi.comp_fst _) hj, integral_fun_fst (fun w => ∑ i, F w i * g w i),
    probReal_univ, one_smul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
