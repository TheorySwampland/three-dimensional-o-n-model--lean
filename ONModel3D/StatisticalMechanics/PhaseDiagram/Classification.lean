module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman

/-! Exact reduction of phase classification to properties of individual
ergodic Gibbs laws. The phase family, its regularity and both mixture
statements are consequences of those properties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν μ : ProbabilityMeasure (SpinConfiguration N)}

theorem norm_sphere (v : MagnetizationSphere N β) :
    ‖v.val‖ = spontaneousMagnetization N β := by
  simpa only [Metric.mem_sphere, dist_zero_right] using v.property

/-- Prescribing a maximal magnetization vector cuts out an exposed face in
the expectation coordinates of the stationary Gibbs states. -/
theorem exposed_maximal_mean (v : MagnetizationSphere N β) :
    IsExposed ℝ
      (readings '' {μ : ProbabilityMeasure (SpinConfiguration N) |
        IsTranslationInvariant μ ∧ IsGibbsState β μ})
      (readings '' {μ : ProbabilityMeasure (SpinConfiguration N) |
        IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ magnetization μ = v.val}) := by
  intro _
  let L : StrongDual ℝ (C(SpinConfiguration N,ℝ) → ℝ) :=
    ContinuousLinearMap.proj (directionTest v.val)
  refine ⟨L,?_⟩
  ext x
  constructor
  · rintro ⟨ν,⟨ht,hg,he⟩,rfl⟩
    refine ⟨⟨ν,⟨ht,hg⟩,rfl⟩,?_⟩
    rintro _ ⟨μ,⟨hμ,gμ⟩,rfl⟩
    change readings μ (directionTest v.val) ≤ readings ν (directionTest v.val)
    rw [readings_directionTest,readings_directionTest,he,real_inner_self_eq_norm_sq,pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_magnetization_le hμ gμ).trans_eq (norm_sphere v).symm) (norm_nonneg _))
  · rintro ⟨⟨ν,⟨ht,hg⟩,rfl⟩,h⟩
    refine ⟨ν,⟨ht,hg,?_⟩,rfl⟩
    obtain ⟨μ,hμ,he⟩ := exists_ergodic_with_mean v
    have hi : readings μ (directionTest v.val) ≤ readings ν (directionTest v.val) :=
      h _ ⟨μ,⟨hμ.2.1,hμ.1⟩,rfl⟩
    rw [readings_directionTest, readings_directionTest, he, real_inner_self_eq_norm_sq] at hi
    have hl := (norm_magnetization_le ht hg).trans_eq (norm_sphere v).symm
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real]
    linarith only [hi,pow_le_pow_left₀ (norm_nonneg _) hl 2]

/-- Uniqueness at a given vector need only be proved among ergodic states.
At maximal length this already implies uniqueness among stationary states. -/
theorem stationary_unique_at_mean_of_ergodic (v : MagnetizationSphere N β)
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState β μ ∧ magnetization μ = v.val}.Subsingleton) :
    {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ magnetization μ = v.val}.Subsingleton := by
  let K := readings '' {μ : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant μ ∧ IsGibbsState β μ}
  let B := readings '' {μ : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ magnetization μ = v.val}
  have he : IsExposed ℝ K B := exposed_maximal_mean v
  have hc := he.isCompact ((isCompact_stationary_gibbs N β).image (continuous_readings N))
  have hconv := he.convex (convex_stationary_readings N β)
  obtain ⟨ν,hν,hv⟩ := exists_ergodic_with_mean v
  have hx : Set.extremePoints ℝ B ⊆ {readings ν} := by
    intro y hy
    obtain ⟨μ,⟨tμ,gμ,eμ⟩,rfl⟩ := hy.1
    have hμ := ergodic_of_extreme_readings tμ gμ
      (he.isExtreme.extremePoints_subset_extremePoints hy)
    exact congrArg readings (hu ⟨hμ,eμ⟩ ⟨hν,hv⟩)
  have hs : B ⊆ {readings ν} := by
    rw [← closure_convexHull_extremePoints hc hconv]
    exact closure_minimal (convexHull_min hx (convex_singleton _)) isClosed_singleton
  intro μ hμ ρ hρ
  exact readings_injective N (Set.subsingleton_singleton (hs ⟨μ,hμ,rfl⟩) (hs ⟨ρ,hρ,rfl⟩))

/-- Continuity of any stationary selection at the maximal vectors follows
from the compact closed graph and pointwise uniqueness there. -/
theorem continuous_phase_of_unique
    {phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)}
    (hp : ∀ v, IsTranslationInvariant (phase v) ∧ IsGibbsState β (phase v) ∧
      magnetization (phase v) = v.val)
    (hu : ∀ v : MagnetizationSphere N β, {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ magnetization μ = v.val}.Subsingleton) :
    Continuous phase := by
  apply continuous_of_isClosed_graph
  have he : Function.graph phase =
      {p : MagnetizationSphere N β × ProbabilityMeasure (SpinConfiguration N) |
        IsTranslationInvariant p.2 ∧ IsGibbsState β p.2} ∩
      {p | magnetization p.2 = p.1.val} := by
    ext ⟨v,μ⟩
    rw [Function.mem_graph]
    constructor
    · rintro rfl
      exact ⟨⟨(hp v).1,(hp v).2.1⟩,(hp v).2.2⟩
    · rintro ⟨⟨ht,hg⟩,hm⟩
      exact hu v (hp v) ⟨ht,hg,hm⟩
  rw [he]
  exact ((isCompact_stationary_gibbs N β).isClosed.preimage continuous_snd).inter
    (isClosed_eq ((continuous_magnetization N).comp continuous_snd)
      (continuous_subtypeVal.comp continuous_fst))

/-- Classification uses exactly the length assertion, uniqueness of the
ergodic law at its mean, and purity against all Gibbs decompositions. -/
theorem classification_iff (N : ℕ+) (β : ℝ) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔
    (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      ‖magnetization ν‖ = spontaneousMagnetization N β) ∧
    (∀ ν μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      IsErgodicGibbsState β μ → magnetization ν = magnetization μ → ν = μ) ∧
    (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      IsPureGibbsState β ν) := by
  constructor
  · rintro ⟨phase,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro ν hν
      obtain ⟨v,rfl⟩ := (hc.ergodic ν).mp hν
      rw [hc.mean,norm_sphere]
    · intro ν μ hν hμ he
      obtain ⟨v,rfl⟩ := (hc.ergodic ν).mp hν
      obtain ⟨w,rfl⟩ := (hc.ergodic μ).mp hμ
      rw [hc.mean,hc.mean] at he
      exact congrArg phase (Subtype.ext he)
    · intro ν hν
      obtain ⟨v,rfl⟩ := (hc.ergodic ν).mp hν
      exact hc.pure v
  rintro ⟨hl,hu,hp⟩
  choose phase he hm using fun v : MagnetizationSphere N β => exists_ergodic_with_mean v
  have hc : Continuous phase := continuous_phase_of_unique
    (fun v => ⟨(he v).2.1,(he v).1,hm v⟩) (fun v => stationary_unique_at_mean_of_ergodic v
      (fun _ hμ _ hρ => hu _ _ hμ.1 hρ.1 (hμ.2.trans hρ.2.symm)))
  refine ⟨phase,classify_of_continuous_family hc hm (fun v => hp _ (he v)) ?_⟩
  intro ν
  constructor
  · intro hν
    let v : MagnetizationSphere N β :=
      ⟨magnetization ν,by rw [Metric.mem_sphere,dist_zero_right,hl ν hν]⟩
    exact ⟨v,hu _ _ (he v) hν (hm v)⟩
  · rintro ⟨v,rfl⟩
    exact he v

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
