module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture
public import ONModel3D.StatisticalMechanics.Reduction

/-! The exact classification for a singleton magnetization sphere. In this
case a unique stationary law still needs to be extreme among all Gibbs laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem unique_stationary_of_unique
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton) :
    {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton :=
  fun _ hμ _ hν => hu hμ.2 hν.2

theorem sphere_eq_zero (hz : spontaneousMagnetization N β = 0)
    (v : MagnetizationSphere N β) : v.val = 0 := by
  apply norm_eq_zero.mp
  simpa only [Metric.mem_sphere, dist_zero_right, hz] using v.property

theorem mixingLaw_unique_zero (hz : spontaneousMagnetization N β = 0)
    (π ρ : ProbabilityMeasure (MagnetizationSphere N β)) : π = ρ := by
  have : Subsingleton (MagnetizationSphere N β) :=
    ⟨fun v w => Subtype.ext ((sphere_eq_zero hz v).trans (sphere_eq_zero hz w).symm)⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s _
  rcases Set.Subsingleton.eq_empty_or_singleton (s := s)
    (fun _ _ _ _ => Subsingleton.elim _ _) with rfl | ⟨x,rfl⟩
  · simp
  · have h : ({x} : Set (MagnetizationSphere N β)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
    rw [h,measure_univ,measure_univ]

theorem classify_of_unique_stationary_pure (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hp : IsPureGibbsState β ν)
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton) :
    ClassifiesPhases β (fun _ : MagnetizationSphere N β => ν) := by
  have hz := spontaneousMagnetization_zero_of_stationary_unique hu
  have hm : magnetization ν = 0 := norm_le_zero_iff.mp
    ((norm_magnetization_le ht hg).trans_eq hz)
  let v : MagnetizationSphere N β := ⟨0,by simp [hz]⟩
  refine classify_of_decomposition (fun _ _ => measurable_const)
    (fun w => hm.trans (sphere_eq_zero hz w).symm) (fun _ => hp) ?_ ?_
  · intro μ
    constructor
    · intro hμ
      exact ⟨v,hu ⟨ht,hg⟩ ⟨hμ.2.1,hμ.1⟩⟩
    · rintro ⟨_,rfl⟩
      exact ergodic_of_pure ht hp
  · intro μ hμ gμ
    have he : μ = ν := hu ⟨hμ,gμ⟩ ⟨ht,hg⟩
    subst μ
    exact ⟨_,phaseMixture_dirac (fun _ => ν) v, fun π _ => mixingLaw_unique_zero hz π _⟩

/-- Uniqueness without any stationarity restriction supplies every clause of
the classification, including extremality in the larger class. -/
theorem classify_of_unique
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton) :
    ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase := by
  obtain ⟨ν,ht,hg⟩ := exists_translationInvariant_gibbs N β
  exact ⟨_,classify_of_unique_stationary_pure ht hg (pure_of_unique hg hu)
    (unique_stationary_of_unique hu)⟩

theorem stationary_unique_of_classify_zero (hz : spontaneousMagnetization N β = 0)
    {phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)}
    (hc : ClassifiesPhases β phase) :
    {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton := by
  intro μ hμ ν hν
  obtain ⟨π,hπ,_⟩ := (hc.decomposition μ).mp hμ
  obtain ⟨ρ,hρ,_⟩ := (hc.decomposition ν).mp hν
  rw [(phaseMixture_iff_eq hc.measurable).mp hπ, (phaseMixture_iff_eq hc.measurable).mp hρ,
    mixingLaw_unique_zero hz π ρ]

theorem ergodic_unique_of_stationary_unique
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    IsErgodicGibbsState β ν :=
  ergodic_of_stationary_extreme ht hg fun _ _ ht' hg' _ _ _ => hu ⟨ht',hg'⟩ ⟨ht,hg⟩

/-- At zero inverse temperature the resampling of the observation window
forgets its exterior. -/
theorem gibbs_unique_zero (N : ℕ+) :
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState 0 μ}.Subsingleton := by
  intro μ hμ ν hν
  apply ext_of_observe
  intro S F
  have he (σ : SpinConfiguration N) :
      resample 0 S (observe F) σ = finiteExpectation 0 S (fun _ => (0 : SpinSpace N)) F := by
    have h (η : Pattern N S) : observe F (fillRegion S σ η) = F η := by
      apply congrArg F
      funext i
      simp [fillRegion, i.property]
    simp only [resample, finiteExpectation, weight, zero_mul, h]
  rw [(isGibbsState_iff _ _).mp hμ S S F, (isGibbsState_iff _ _).mp hν S S F]
  simp only [he, integral_const, probReal_univ, one_smul]

theorem classify_zero (N : ℕ+) :
    ∃ phase : MagnetizationSphere N 0 → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases 0 phase :=
  classify_of_unique (gibbs_unique_zero N)

theorem spontaneousMagnetization_zero (N : ℕ+) : spontaneousMagnetization N 0 = 0 :=
  spontaneousMagnetization_zero_of_stationary_unique (unique_stationary_of_unique (gibbs_unique_zero N))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
