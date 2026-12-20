module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! A continuous family of Gibbs laws giving a pure barycenter is constant
on the support of the mixing distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory
open scoped NNReal

variable {N : ℕ+} {β : ℝ} {A : Type*} [MeasurableSpace A]
  {P : A → ProbabilityMeasure (SpinConfiguration N)}
  {π : ProbabilityMeasure A} {E : Set A}

private def givenEvent (π : ProbabilityMeasure A) (E : Set A) (hp : π.toMeasure E ≠ 0) :
    ProbabilityMeasure A :=
  ⟨cond π.toMeasure E, cond_isProbabilityMeasure hp⟩

private theorem mass_smul_givenEvent (hp : π.toMeasure E ≠ 0) :
    (π.toMeasure E).toNNReal • (givenEvent π E hp).toMeasure = π.toMeasure.restrict E := by
  rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  change π.toMeasure E • (cond π.toMeasure E) = _
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_smul]

private theorem mixture_openSegment
    (h : ∀ B, MeasurableSet B → Measurable fun a => (P a).toMeasure B)
    (hE : MeasurableSet E) (hp : π.toMeasure E ≠ 0) (hq : π.toMeasure Eᶜ ≠ 0) :
    (mixture P h π).toMeasure ∈ openSegment ℝ≥0
      (mixture P h (givenEvent π E hp)).toMeasure
      (mixture P h (givenEvent π Eᶜ hq)).toMeasure := by
  refine ⟨(π.toMeasure E).toNNReal,(π.toMeasure Eᶜ).toNNReal,
    ENNReal.toNNReal_pos hp (measure_ne_top _ _), ENNReal.toNNReal_pos hq (measure_ne_top _ _),
    ?_,?_⟩
  · rw [← ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hE, measure_univ, ENNReal.toNNReal_one]
  · apply Measure.ext
    intro B hB
    rw [add_apply, smul_apply, smul_apply,
      mixture_apply h _ hB, mixture_apply h _ hB, mixture_apply h _ hB,
      ← lintegral_smul_measure, ← lintegral_smul_measure, mass_smul_givenEvent hp,
      mass_smul_givenEvent hq, ← lintegral_add_measure, Measure.restrict_add_restrict_compl hE]

private theorem givenEvent_mixture_of_pure
    {h : ∀ B, MeasurableSet B → Measurable fun a => (P a).toMeasure B}
    (hg : ∀ a, IsGibbsState β (P a)) (hu : IsPureGibbsState β (mixture P h π))
    (hE : MeasurableSet E) (hp : π.toMeasure E ≠ 0) (hq : π.toMeasure Eᶜ ≠ 0) :
    mixture P h (givenEvent π E hp) = mixture P h π := by
  apply ProbabilityMeasure.toMeasure_injective
  exact hu.2 ⟨_,gibbs_mixture h (givenEvent π E hp) hg,rfl⟩
    ⟨_,gibbs_mixture h (givenEvent π Eᶜ hq) hg,rfl⟩ (mixture_openSegment h hE hp hq)

variable [TopologicalSpace A] [OpensMeasurableSpace A] [CompactSpace A]

theorem ae_reading_of_pure_mixture (hc : Continuous P)
    (hg : ∀ a, IsGibbsState β (P a))
    (hu : IsPureGibbsState β (mixture P (measurable_event_of_continuous hc) π))
    (F : C(SpinConfiguration N, ℝ)) :
    (fun a => ∫ σ, F σ ∂(P a).toMeasure) =ᵐ[π.toMeasure]
      fun _ => ∫ σ, F σ ∂(mixture P (measurable_event_of_continuous hc) π).toMeasure := by
  let f := fun a => ∫ σ, F σ ∂(P a).toMeasure
  have hf : Continuous f := (ProbabilityMeasure.continuous_integral_continuousMap F).comp hc
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _) ?_
  intro E hE _
  by_cases hp : π.toMeasure E = 0
  · simp [Measure.restrict_eq_zero.mpr hp]
  by_cases hq : π.toMeasure Eᶜ = 0
  · rw [show π.toMeasure.restrict E = π.toMeasure from
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hq)]
    simp only [integral_const, probReal_univ, one_smul,
      integral_mixture _ π F.continuous]
  have he := givenEvent_mixture_of_pure hg hu hE hp hq
  rw [← mass_smul_givenEvent hp, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_const, probReal_univ, one_smul, ← he, integral_mixture _ _ F.continuous]

theorem eq_of_pure_mixture (hc : Continuous P)
    (hg : ∀ a, IsGibbsState β (P a)) [π.toMeasure.IsOpenPosMeasure]
    (hu : IsPureGibbsState β (mixture P (measurable_event_of_continuous hc) π))
    (a : A) : P a = mixture P (measurable_event_of_continuous hc) π := by
  apply ext_of_observe
  intro S F
  have he := ae_reading_of_pure_mixture hc hg hu (observe F)
  exact congrFun (Measure.eq_of_ae_eq he
    ((ProbabilityMeasure.continuous_integral_continuousMap (observe F)).comp hc)
    continuous_const) a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
