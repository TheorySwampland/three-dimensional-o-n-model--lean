module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Two Gibbs measures at the same temperature use the same update.
Consequently the density of an absolutely continuous component
equals its own conditional expectation outside every finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Set
open scoped ENNReal

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

def density (ν μ : ProbabilityMeasure (SpinConfiguration N)) (σ : SpinConfiguration N) : ℝ :=
  (ν.toMeasure.rnDeriv μ.toMeasure σ).toReal

theorem density_integrable (ν μ : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (density ν μ) μ.toMeasure := Measure.integrable_toReal_rnDeriv

theorem density_integral (hac : ν.toMeasure ≪ μ.toMeasure) (F : SpinConfiguration N → ℝ) :
    (∫ σ, density ν μ σ * F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure :=
  integral_toReal_rnDeriv_mul hac

theorem product_integrable {g : SpinConfiguration N → ℝ} (hg : Integrable g μ.toMeasure)
    (F : C(SpinConfiguration N,ℝ)) : Integrable (g * ⇑F) μ.toMeasure :=
  hg.mul_bdd F.continuous.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)

theorem outside_density_integral (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hac : ν.toMeasure ≪ μ.toMeasure) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, μ.toMeasure[density ν μ | outside N Λ] σ * F σ ∂μ.toMeasure) =
      ∫ σ, F σ ∂ν.toMeasure := by
  let g := density ν μ
  let G := μ.toMeasure[g | outside N Λ]
  have hi : Integrable G μ.toMeasure := integrable_condExp
  have hj : Integrable F μ.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : μ.toMeasure[G * ⇑F | outside N Λ] =ᵐ[μ.toMeasure]
      G * μ.toMeasure[⇑F | outside N Λ] :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp (product_integrable hi F) hj
  have h₂ : μ.toMeasure[g * resample β Λ F | outside N Λ] =ᵐ[μ.toMeasure] G * resample β Λ F :=
    condExp_mul_of_stronglyMeasurable_right (measurable_resample_outside β Λ F).stronglyMeasurable
      (product_integrable (density_integrable ν μ) (updated β Λ F)) (density_integrable ν μ)
  have h₃ := h₁.trans ((EventuallyEq.rfl.mul (resample_condExp hg Λ F).symm).trans h₂.symm)
  have he := integral_congr_ae h₃
  rw [integral_condExp (outside_le N Λ),integral_condExp (outside_le N Λ)] at he
  refine he.trans ((density_integral hac (resample β Λ F)).trans ?_)
  rw [integral_update_of_gibbs hν Λ
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw]

private theorem density_eq {g : SpinConfiguration N → ℝ} (hm : Measurable g)
    (hi : Integrable g μ.toMeasure) (hn : 0 ≤ᵐ[μ.toMeasure] g)
    (he : ∀ F : C(SpinConfiguration N,ℝ),
      (∫ σ, g σ * F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure) :
    density ν μ =ᵐ[μ.toMeasure] g := by
  let f (σ) := ENNReal.ofReal (g σ)
  have hf : Measurable f := hm.ennreal_ofReal
  have hfin : IsFiniteMeasure (μ.toMeasure.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_lt_top
  have hν : μ.toMeasure.withDensity f = ν.toMeasure := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply Eq.trans _ (he F.toContinuousMap)
    apply integral_congr_ae
    filter_upwards [hn] with σ hσ
    unfold f
    rw [ENNReal.toReal_ofReal hσ]
    rfl
  have hr := Measure.rnDeriv_withDensity μ.toMeasure hf
  rw [hν] at hr
  filter_upwards [hr,hn] with σ hσ hpos
  rw [density,hσ]
  unfold f
  rw [ENNReal.toReal_ofReal hpos]

theorem density_outside (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hac : ν.toMeasure ≪ μ.toMeasure) (Λ : Finset Site) :
    density ν μ =ᵐ[μ.toMeasure] μ.toMeasure[density ν μ | outside N Λ] := by
  refine density_eq (stronglyMeasurable_condExp.measurable.mono (outside_le N Λ) le_rfl)
    integrable_condExp (condExp_nonneg ?_) (outside_density_integral hg hν hac Λ)
  exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
