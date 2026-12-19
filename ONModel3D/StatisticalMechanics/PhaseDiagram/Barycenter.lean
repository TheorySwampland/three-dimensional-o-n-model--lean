module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Identification
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme
import Mathlib.Analysis.Convex.KreinMilman

/-! A continuous family covering the ergodic stationary Gibbs states
also generates every stationary Gibbs state by a probability mixture.
We work in the locally convex space of expectation coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open scoped NNReal ENNReal

variable {A : Type*} [MeasurableSpace A] {N : ℕ+} {β : ℝ}
  {phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)}

/-- Event probabilities of a weakly continuous family are measurable.
Approximate closed sets first and then use the generating pi-system. -/
theorem measurable_event_of_continuous [TopologicalSpace A] [OpensMeasurableSpace A]
    {P : A → ProbabilityMeasure (SpinConfiguration N)} (hc : Continuous P) :
    ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E := by
  have hm : Measurable fun a => (P a).toMeasure := by
    apply Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    · intro E hE
      have h : IsClosed E := hE
      refine measurable_of_tendsto_metrizable
        (f := fun n a => ∫⁻ σ, (h.apprSeq n σ : ℝ≥0∞) ∂(P a).toMeasure)
        (fun n => ?_) (tendsto_pi_nhds.mpr fun a => ?_)
      · exact ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
          (h.apprSeq n)).comp hc).measurable
      · exact HasOuterApproxClosed.tendsto_lintegral_apprSeq h _
    · simp
  exact fun _ hE => (Measure.measurable_coe hE).comp hm

/-- A binary convex combination of probability laws. -/
def pairLaw (μ ν : ProbabilityMeasure A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : ProbabilityMeasure A :=
  ⟨a.toNNReal • μ.toMeasure + b.toNNReal • ν.toMeasure, by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul,
      ← Real.toNNReal_add ha hb, hab, Real.toNNReal_one, one_smul]⟩

theorem integral_pairLaw [TopologicalSpace A] [CompactSpace A] [OpensMeasurableSpace A]
    (μ ν : ProbabilityMeasure A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) {F : A → ℝ} (hc : Continuous F) :
    (∫ x, F x ∂(pairLaw μ ν ha hb hab).toMeasure) =
      a * (∫ x, F x ∂μ.toMeasure) + b * ∫ x, F x ∂ν.toMeasure := by
  change (∫ x, F x ∂(a.toNNReal • μ.toMeasure + b.toNNReal • ν.toMeasure)) = _
  rw [integral_add_measure
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, smul_eq_mul, smul_eq_mul]

theorem pairLaw_stationary {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsTranslationInvariant μ) (hν : IsTranslationInvariant ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    IsTranslationInvariant (pairLaw μ ν ha hb hab) := by
  apply (translationInvariant_iff _).mpr
  intro x
  apply ext_of_observe
  intro S F
  have hc : Continuous fun σ => observe F (shift x σ) :=
    (observe F).continuous.comp (continuous_shift x)
  rw [integral_translate _ _ (observe F).continuous, integral_pairLaw _ _ _ _ _ hc,
    integral_pairLaw _ _ _ _ _ (observe F).continuous, ← integral_translate x μ (observe F).continuous,
    ← integral_translate x ν (observe F).continuous,
    (translationInvariant_iff μ).mp hμ x, (translationInvariant_iff ν).mp hν x]

theorem pairLaw_gibbs {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    IsGibbsState β (pairLaw μ ν ha hb hab) := by
  rw [isGibbsState_iff]
  intro Λ S F
  rw [integral_pairLaw _ _ _ _ _ (observe F).continuous,
    integral_pairLaw _ _ _ _ _ (continuous_resample β Λ (observe F)),
    (isGibbsState_iff _ _).mp hμ Λ S F, (isGibbsState_iff _ _).mp hν Λ S F]

theorem convex_stationary_readings (N : ℕ+) (β : ℝ) :
    Convex ℝ (readings '' {ν : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant ν ∧ IsGibbsState β ν}) := by
  rintro _ ⟨μ,⟨hμ,gμ⟩,rfl⟩ _ ⟨ν,⟨hν,gν⟩,rfl⟩ a b ha hb hab
  refine ⟨pairLaw μ ν ha hb hab,⟨pairLaw_stationary hμ hν ha hb hab,
    pairLaw_gibbs gμ gν ha hb hab⟩,?_⟩
  funext F
  exact integral_pairLaw μ ν ha hb hab F.continuous

theorem ergodic_of_extreme_readings {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (he : readings ν ∈ Set.extremePoints ℝ (readings ''
      {μ : ProbabilityMeasure (SpinConfiguration N) | IsTranslationInvariant μ ∧ IsGibbsState β μ})) :
    IsErgodicGibbsState β ν := by
  apply ergodic_of_stationary_extreme ht hg
  intro μ ρ tμ gμ tρ gρ hs
  exact readings_injective N (he.2 ⟨μ,⟨tμ,gμ⟩,rfl⟩ ⟨ρ,⟨tρ,gρ⟩,rfl⟩ (readings_openSegment hs))

/-- Barycenters vary continuously in the mixing law. -/
theorem continuous_mixture (hc : Continuous phase)
    (hp : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E) :
    Continuous (mixture phase hp) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_mixture hp _ F.continuous]
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,(ProbabilityMeasure.continuous_integral_continuousMap F).comp hc⟩ :
      C(MagnetizationSphere N β,ℝ))

theorem convex_mixture_range (hc : Continuous phase)
    (hp : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E) :
    Convex ℝ (Set.range (readings ∘ mixture phase hp)) := by
  rintro _ ⟨π,rfl⟩ _ ⟨ρ,rfl⟩ a b ha hb hab
  refine ⟨pairLaw π ρ ha hb hab,?_⟩
  funext F
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, readings,
    integral_mixture hp _ F.continuous]
  exact integral_pairLaw π ρ ha hb hab ((ProbabilityMeasure.continuous_integral_continuousMap
    F).comp hc)

/-- Existence of a mixing distribution from coverage of ergodic laws. -/
theorem phaseMixture_exists (hc : Continuous phase)
    (he : ∀ ν, IsErgodicGibbsState β ν → ∃ v, phase v = ν)
    {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    ∃ π, IsPhaseMixture phase π ν := by
  let K := readings '' {μ : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant μ ∧ IsGibbsState β μ}
  have hK : IsCompact K := (isCompact_stationary_gibbs N β).image (continuous_readings N)
  have hp := measurable_event_of_continuous hc
  let B := Set.range (readings ∘ mixture phase hp)
  have hb : IsClosed B := (isCompact_range
    ((continuous_readings N).comp (continuous_mixture hc hp))).isClosed
  have hx : Set.extremePoints ℝ K ⊆ B := by
    intro y hy
    obtain ⟨μ,⟨tμ,gμ⟩,rfl⟩ := hy.1
    obtain ⟨v,rfl⟩ := he μ (ergodic_of_extreme_readings tμ gμ hy)
    exact ⟨_,congrArg readings ((phaseMixture_iff_eq hp).mp (phaseMixture_dirac phase v)).symm⟩
  have hsub : K ⊆ B := by
    rw [← closure_convexHull_extremePoints hK (convex_stationary_readings N β)]
    exact closure_minimal (convexHull_min hx (convex_mixture_range hc hp)) hb
  obtain ⟨π,hπ⟩ := hsub (show readings ν ∈ K from ⟨ν,⟨ht,hg⟩,rfl⟩)
  exact ⟨π,(phaseMixture_iff_eq hp).mpr (readings_injective N hπ.symm)⟩

/-- The analytic input can be given as a continuous family of pure ergodic
laws with specified means covering every ergodic Gibbs state. All mixture
clauses of the original statement then follow. -/
theorem classify_of_continuous_family (hc : Continuous phase)
    (hm : ∀ v, magnetization (phase v) = v.val)
    (hp : ∀ v, IsPureGibbsState β (phase v))
    (he : ∀ ν, IsErgodicGibbsState β ν ↔ ∃ v, phase v = ν) :
    ClassifiesPhases β phase := by
  have hmbl := measurable_event_of_continuous hc
  refine classify_of_decomposition hmbl hm hp he ?_
  intro ν ht hg
  obtain ⟨π,hπ⟩ := phaseMixture_exists hc (fun μ => (he μ).mp) ht hg
  exact ⟨π,hπ,fun _ hρ =>
    mixingLaw_unique hmbl hm (fun v => (he _).mpr ⟨v,rfl⟩) hρ hπ⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
