module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Factor

/-! Relative density of the full replica experiment, and decomposition of its logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Replica Linear Heat
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ} {b : κ → Bool}
  {ρ μ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
local notation "E" => (ι → ℝ)

theorem law_change (hp : stackPrior ρ κ = (stackPrior μ κ).withDensity (priorRatio ρ μ κ))
    (hm : Measurable fun u : Sample κ ι => likelihood μ b σ u.1 u.2)
    (hσ : 0 < σ) :
    law ρ b σ = (law μ b σ).withDensity (ratio ρ μ b σ) := by
  have hn : Measurable (fun u : Sample κ ι => normalizer ρ μ b σ u.2) :=
    (measurable_normalizer ρ μ b σ).comp measurable_snd
  have hr : Measurable (fun u : Sample κ ι => likelihood ρ b σ u.1 u.2) := by
    simp_rw [likelihood_change ρ μ b hσ]
    exact hm.mul hn
  erw [law_withDensity, law_withDensity, hp, prod_withDensity_left (measurable_priorRatio ρ μ κ),
    ← withDensity_mul _ ((measurable_priorRatio ρ μ κ).comp measurable_fst) hr.ennreal_ofReal,
    ← withDensity_mul _ hm.ennreal_ofReal (measurable_ratio ρ μ b σ)]
  congr 1
  ext u
  simp only [Pi.mul_apply, Function.comp_apply, ratio, likelihood_change ρ μ b hσ,
    ENNReal.ofReal_mul' (normalizer_pos ρ μ b hσ _).le]
  rw [mul_left_comm]

/-- The sum of all the log prior ratios, with a correction for each posterior read. -/
def logRatio (ρ μ : Measure E) (b : κ → Bool) (σ : ℝ) (u : Sample κ ι) : ℝ :=
  (∑ a, llr ρ μ (replica u.1 a)) -
    ∑ k, readingRatio ρ μ (scale b σ (some k)) (reading b u.2 (some k))

theorem ae_logRatio (h : ρ ≪ μ) (hσ : 0 < σ)
    (hm : ∀ a : Option κ, (law ρ b σ).map (fun u => replica u.1 a) = ρ) :
    (fun u => Real.log (ratio ρ μ b σ u).toReal) =ᵐ[law ρ b σ] logRatio ρ μ b σ := by
  have hp : ∀ᵐ u ∂law ρ b σ, ∀ a : Option κ, 0 < (ρ.rnDeriv μ (replica u.1 a)).toReal := by
    refine ae_all_iff.mpr fun a => ?_
    have hdec := Measure.haveLebesgueDecomposition_of_sigmaFinite ρ μ
    have hm' : Measurable (fun u : Sample κ ι => replica u.1 a) :=
      (measurable_replica a).comp measurable_fst
    refine ae_of_ae_map hm'.aemeasurable (p := fun x => 0 < (ρ.rnDeriv μ x).toReal) ?_
    rw [hm a]
    filter_upwards [exp_llr_of_ac ρ μ h] with x hx
    rw [← hx]
    exact Real.exp_pos _
  filter_upwards [hp] with u hu
  rw [ratio, ENNReal.toReal_mul, ENNReal.toReal_ofReal (normalizer_pos ρ μ b hσ _).le,
    priorRatio, ENNReal.toReal_prod, Real.log_mul (Finset.prod_pos fun a _ => hu a).ne'
      (normalizer_pos ρ μ b hσ _).ne', Real.log_prod (fun a _ => (hu a).ne'),
    log_normalizer ρ μ b hσ, logRatio, sub_eq_add_neg]
  rfl

theorem law_llr [IsProbabilityMeasure (law μ b σ)] (h : ρ ≪ μ) (hσ : 0 < σ)
    (he : law ρ b σ = (law μ b σ).withDensity (ratio ρ μ b σ))
    (hm : ∀ a : Option κ, (law ρ b σ).map (fun u => replica u.1 a) = ρ) :
    law ρ b σ ≪ law μ b σ ∧
      llr (law ρ b σ) (law μ b σ) =ᵐ[law ρ b σ] logRatio ρ μ b σ := by
  have ha : law ρ b σ ≪ law μ b σ := by
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  have hr : (law ρ b σ).rnDeriv (law μ b σ) =ᵐ[law μ b σ] ratio ρ μ b σ := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ (measurable_ratio ρ μ b σ)
  refine ⟨ha, Filter.EventuallyEq.trans ?_ (ae_logRatio h hσ hm)⟩
  filter_upwards [ha.ae_le hr] with u hu
  simp only [llr_def, hu]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
