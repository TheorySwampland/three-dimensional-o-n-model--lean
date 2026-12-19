module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Measure-theoretic realization of mixtures and stability of the full
DLR equations. The measurable phase family is an input to this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Type*} [MeasurableSpace A] {P : A → ProbabilityMeasure (SpinConfiguration N)}

/-- Mix an event-measurable family of spin laws. -/
def mixture (P : A → ProbabilityMeasure (SpinConfiguration N))
    (h : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (π : ProbabilityMeasure A) : ProbabilityMeasure (SpinConfiguration N) :=
  ⟨π.toMeasure.bind (fun a => (P a).toMeasure), isProbabilityMeasure_bind
    (Measure.measurable_of_measurable_coe _ h).aemeasurable
    (Eventually.of_forall fun a => (P a).property)⟩

theorem mixture_apply (h : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (π : ProbabilityMeasure A) {E : Set (SpinConfiguration N)} (hE : MeasurableSet E) :
    (mixture P h π).toMeasure E = ∫⁻ a, (P a).toMeasure E ∂π.toMeasure :=
  Measure.bind_apply hE (Measure.measurable_of_measurable_coe _ h).aemeasurable

theorem integral_mixture (h : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (π : ProbabilityMeasure A) {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(mixture P h π).toMeasure) =
      ∫ a, ∫ σ, F σ ∂(P a).toMeasure ∂π.toMeasure := by
  let κ : Kernel A (SpinConfiguration N) :=
    ⟨fun a => (P a).toMeasure, Measure.measurable_of_measurable_coe _ h⟩
  have hi : Integrable F (mixture P h π).toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact Kernel.integral_comp (a := ()) (κ := Kernel.const Unit π.toMeasure) (η := κ)
    (f := F) hi

theorem translationInvariant_mixture
    (h : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (π : ProbabilityMeasure A) (ht : ∀ a, IsTranslationInvariant (P a)) :
    IsTranslationInvariant (mixture P h π) := by
  intro x
  refine ⟨(continuous_shift x).measurable, ?_⟩
  change ((mixture P h π).toMeasure.map (shift x)) = _
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply (continuous_shift x).measurable hE,
    mixture_apply h π ((continuous_shift x).measurable hE), mixture_apply h π hE]
  apply lintegral_congr
  intro a
  exact (Measure.map_apply (μ := (P a).toMeasure) (continuous_shift x).measurable hE).symm.trans
    (congrArg (fun ρ : Measure (SpinConfiguration N) => ρ E) (ht a x).map_eq)

theorem gibbs_mixture (h : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (π : ProbabilityMeasure A) (hg : ∀ a, IsGibbsState β (P a)) :
    IsGibbsState β (mixture P h π) := by
  rw [isGibbsState_iff]
  intro Λ S F
  rw [integral_mixture h π (observe F).continuous,
    integral_mixture h π (continuous_resample β Λ (observe F))]
  exact integral_congr_ae (Eventually.of_forall fun a => hg a Λ S F)

variable {phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)}
  {π : ProbabilityMeasure (MagnetizationSphere N β)}

theorem phaseMixture_iff_eq
    (h : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E) :
    IsPhaseMixture phase π ν ↔ ν = mixture phase h π := by
  constructor
  · intro hm
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.ext fun E hE => (hm E hE).trans (mixture_apply h π hE).symm
  · rintro rfl E hE
    exact mixture_apply h π hE

theorem phaseMixture_dirac (phase : MagnetizationSphere N β →
    ProbabilityMeasure (SpinConfiguration N)) (v : MagnetizationSphere N β) :
    IsPhaseMixture phase ⟨Measure.dirac v, inferInstance⟩ (phase v) := by
  intro E _
  exact (lintegral_dirac v (fun x => (phase x).toMeasure E)).symm

/-- Realization in the original definition follows from measurability,
translation invariance and the DLR property of the individual phases. -/
theorem phase_realization
    (h : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E)
    (hp : ∀ v, IsTranslationInvariant (phase v) ∧ IsGibbsState β (phase v))
    (π : ProbabilityMeasure (MagnetizationSphere N β)) :
    ∃! ν, IsPhaseMixture phase π ν ∧ IsTranslationInvariant ν ∧ IsGibbsState β ν :=
  ⟨mixture phase h π,
    ⟨(phaseMixture_iff_eq h).mpr rfl, translationInvariant_mixture h π (fun v => (hp v).1),
      gibbs_mixture h π (fun v => (hp v).2)⟩,
    fun _ hu => (phaseMixture_iff_eq h).mp hu.1⟩

theorem classify_of_decomposition
    (h : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E)
    (hm : ∀ v, magnetization (phase v) = v.val)
    (hp : ∀ v, IsPureGibbsState β (phase v))
    (he : ∀ ν, IsErgodicGibbsState β ν ↔ ∃ v, phase v = ν)
    (hd : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν →
      ∃! π, IsPhaseMixture phase π ν) :
    ClassifiesPhases β phase := by
  have hg (v) := (he (phase v)).mpr ⟨v,rfl⟩
  have ht (v) := (hg v).2.1
  have hb (v) := (hg v).1
  refine ⟨h,hm,hp,he,fun ν => ⟨fun hν => hd ν hν.1 hν.2, ?_⟩,
    fun π => (phase_realization h (fun v => ⟨ht v,hb v⟩) π).exists⟩
  rintro ⟨π,hπ,_⟩
  rw [(phaseMixture_iff_eq h).mp hπ]
  exact ⟨translationInvariant_mixture h π ht, gibbs_mixture h π hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
