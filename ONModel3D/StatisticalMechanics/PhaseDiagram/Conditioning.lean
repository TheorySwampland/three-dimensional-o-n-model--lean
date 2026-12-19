module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exterior
public import Mathlib.Probability.ConditionalProbability

/-! Conditioning on an invariant event preserves all DLR equations. In
particular a stationary pure Gibbs law is ergodic for the whole translation
group, with invariance of events understood modulo null sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory
open scoped NNReal ENNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {E : Set (SpinConfiguration N)}

def condition (ν : ProbabilityMeasure (SpinConfiguration N)) (E : Set (SpinConfiguration N))
    (hp : ν.toMeasure E ≠ 0) : ProbabilityMeasure (SpinConfiguration N) :=
  ⟨cond ν.toMeasure E, cond_isProbabilityMeasure hp⟩

theorem condition_self (hE : MeasurableSet E) (hp : ν.toMeasure E ≠ 0) :
    (condition ν E hp).toMeasure E = 1 := by
  change (cond ν.toMeasure E) E = 1
  rw [cond_apply hE, Set.inter_self, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

theorem condition_stationary (ht : IsTranslationInvariant ν) (hE : MeasurableSet E)
    (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ E ↔ σ ∈ E) (hp : ν.toMeasure E ≠ 0) :
    IsTranslationInvariant (condition ν E hp) := by
  intro a
  have he : shift a ⁻¹' E =ᵐ[ν.toMeasure] E := eventuallyEqSet_iff.mpr (hinv a)
  have hr : MeasurePreserving (shift a) (ν.toMeasure.restrict E) (ν.toMeasure.restrict E) := by
    have h : MeasurePreserving (shift a) (ν.toMeasure.restrict (shift a ⁻¹' E))
        (ν.toMeasure.restrict E) := (ht a).restrict_preimage hE
    rwa [Measure.restrict_congr_set he] at h
  exact hr.smul_measure (ν.toMeasure E)⁻¹

theorem condition_gibbs (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hE : MeasurableSet E) (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ E ↔ σ ∈ E)
    (hp : ν.toMeasure E ≠ 0) : IsGibbsState β (condition ν E hp) := by
  rw [isGibbsState_iff]
  intro Λ S F
  let g := E.indicator fun _ => (1 : ℝ)
  have hi : Integrable g ν.toMeasure := (integrable_const _).indicator hE
  have he (a) : ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ := by
    filter_upwards [hinv a] with σ hσ
    by_cases h : σ ∈ E
    · rw [show g (shift a σ) = 1 from Set.indicator_of_mem (hσ.mpr h) _,
        show g σ = 1 from Set.indicator_of_mem h _]
    · exact (Set.indicator_of_notMem (mt hσ.mp h) (fun _ => (1 : ℝ))).trans
        (Set.indicator_of_notMem h _).symm
  have hz := integral_residual_invariant ht hg hi he Λ F
  have heq (σ : SpinConfiguration N) :
      (observe F σ - resample β Λ (observe F) σ) * g σ =
      E.indicator (fun τ => observe F τ - resample β Λ (observe F) τ) σ := by
    by_cases h : σ ∈ E <;> simp [g,h]
  simp only [heq] at hz
  rw [integral_indicator hE, integral_sub
    ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at hz
  change (∫ σ, observe F σ ∂cond ν.toMeasure E) =
    ∫ σ, resample β Λ (observe F) σ ∂cond ν.toMeasure E
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure, sub_eq_zero.mp hz]

theorem condition_openSegment (hE : MeasurableSet E) (hp : ν.toMeasure E ≠ 0)
    (hq : ν.toMeasure Eᶜ ≠ 0) :
    ν.toMeasure ∈ openSegment ℝ≥0 (condition ν E hp).toMeasure (condition ν Eᶜ hq).toMeasure := by
  refine ⟨(ν.toMeasure E).toNNReal,(ν.toMeasure Eᶜ).toNNReal,
    ENNReal.toNNReal_pos hp (measure_ne_top _ _), ENNReal.toNNReal_pos hq (measure_ne_top _ _),
    ?_, ?_⟩
  · rw [← ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hE, measure_univ, ENNReal.toNNReal_one]
  · have he (S : Set (SpinConfiguration N)) (h : ν.toMeasure S ≠ 0) :
        (ν.toMeasure S).toNNReal • (condition ν S h).toMeasure = ν.toMeasure.restrict S := by
      rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (measure_ne_top _ _)]
      change ν.toMeasure S • (cond ν.toMeasure S) = _
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
    rw [he E hp, he Eᶜ hq, Measure.restrict_add_restrict_compl hE]

/-- To prove ergodicity it is enough to preclude a nontrivial decomposition
within the smaller class of stationary Gibbs laws. -/
theorem ergodic_of_stationary_extreme (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hext : ∀ μ ρ : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant μ → IsGibbsState β μ → IsTranslationInvariant ρ → IsGibbsState β ρ →
      ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure → μ = ν) :
    IsErgodicGibbsState β ν := by
  refine ⟨hg,ht,?_⟩
  intro E hE hinv
  by_cases hp : ν.toMeasure E = 0
  · exact Or.inl hp
  right
  by_cases hq : ν.toMeasure Eᶜ = 0
  · simpa only [hq, add_zero, measure_univ] using measure_add_measure_compl
      (μ := ν.toMeasure) hE
  have hc (a) : ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ Eᶜ ↔ σ ∈ Eᶜ :=
    (hinv a).mono fun _ h => not_congr h
  have hu := hext (condition ν E hp) (condition ν Eᶜ hq)
    (condition_stationary ht hE hinv hp) (condition_gibbs ht hg hE hinv hp)
    (condition_stationary ht hE.compl hc hq) (condition_gibbs ht hg hE.compl hc hq)
    (condition_openSegment hE hp hq)
  have hs := condition_self hE hp
  rwa [hu] at hs

theorem ergodic_of_pure (ht : IsTranslationInvariant ν) (hp : IsPureGibbsState β ν) :
    IsErgodicGibbsState β ν := by
  obtain ⟨μ,hμ,he⟩ := hp.1
  have hg : IsGibbsState β ν := (ProbabilityMeasure.toMeasure_injective he) ▸ hμ
  apply ergodic_of_stationary_extreme ht hg
  intro μ ρ _ hμ _ hρ hs
  exact ProbabilityMeasure.toMeasure_injective (hp.2 ⟨μ,hμ,rfl⟩ ⟨ρ,hρ,rfl⟩ hs)

theorem pure_of_unique (hg : IsGibbsState β ν)
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton) :
    IsPureGibbsState β ν := by
  refine ⟨⟨ν,hg,rfl⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ _ _ _
  exact congrArg ProbabilityMeasure.toMeasure (hu hμ hg)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
