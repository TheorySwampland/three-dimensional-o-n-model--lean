module

public import ONModel3D.StatisticalMechanics.Translation

/-! Exact reductions for the two critical-state questions. The existence of a
Gibbs cluster point does not imply uniqueness of its law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- It suffices, for the free-state question alone, to make each fixed scalar
observation Cauchy. The simultaneous limiting law comes from compactness. -/
theorem exists_unique_free_iff_cauchy (N : ℕ+) (β : ℝ) :
    (∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν) ↔
      ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
        CauchySeq (fun r => freeExpectation β r S F) := by
  constructor
  · rintro ⟨ν,hν,_⟩ S F
    exact (hν S F).cauchySeq
  intro h
  obtain ⟨ν,φ,hφ,_,hu⟩ := exists_free_gibbs_subseq N β
  have hν : IsFreeBoundaryState β ν := fun S F =>
    tendsto_nhds_of_cauchySeq_of_subseq (h S F) hφ.tendsto_atTop (hu S F)
  exact ⟨ν,hν,fun _ hμ => free_unique hμ hν⟩

/-- Equivalently, identify only the cluster points of free cubes with one
chosen exterior extension. No claim about other Gibbs laws is needed. -/
theorem exists_unique_free_iff_cluster (N : ℕ+) (β : ℝ) (σ : ℕ → SpinConfiguration N) :
    (∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν) ↔
      {ν | MapClusterPt ν atTop (fun r => volumeLaw β (box r) 0 (σ r))}.Subsingleton := by
  constructor
  · rintro ⟨ν,hν,_⟩
    have ht := (isFreeBoundaryState_iff_tendsto β ν σ).mp hν
    apply Set.subsingleton_of_forall_eq ν
    intro μ hμ
    exact eq_of_nhds_neBot (ClusterPt.mono hμ ht)
  intro h
  obtain ⟨ν,φ,hφ,_,hu⟩ := exists_gibbs_subseq (β := β) tendsto_const_nhds
    eventually_subset_box (fun _ => 0) σ
  have hν : IsFreeBoundaryState β ν :=
    (isFreeBoundaryState_iff_tendsto β ν σ).mpr
      (tendsto_nhds_of_unique_mapClusterPt fun _ hμ =>
        h hμ (hu.mapClusterPt.of_comp hφ.tendsto_atTop))
  exact ⟨ν,hν,fun _ hμ => free_unique hμ hν⟩

/-- Once every Gibbs law equals `ν`, every exhaustion converges to it, including
when inverse temperatures approach `β` and the boundary varies. -/
theorem tendsto_volume_of_unique {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {Ω : ι → Finset Site}
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → μ = ν)
    (ht : Tendsto t l (𝓝 β)) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (b : ι → Site → SpinSpace N) (σ : ι → SpinConfiguration N) :
    Tendsto (fun i => volumeLaw (t i) (Ω i) (b i) (σ i)) l (𝓝 ν) :=
  tendsto_nhds_of_unique_mapClusterPt fun μ hμ => h μ (gibbs_of_volume_cluster ht hΩ hμ)

theorem free_of_unique
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → μ = ν) :
    IsFreeBoundaryState β ν := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  exact (isFreeBoundaryState_iff_tendsto β ν (fun _ _ => s)).mpr
    (tendsto_volume_of_unique h tendsto_const_nhds eventually_subset_box _ _)

theorem translationInvariant_of_unique
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → μ = ν) :
    IsTranslationInvariant ν :=
  (translationInvariant_iff ν).mpr fun a =>
    h _ (gibbs_translate (free_isGibbs (free_of_unique h)) a)

/-- The first goal follows from uniqueness of Gibbs laws at the bulk threshold. -/
theorem exists_unique_critical_free_state_of_gibbs_unique (N : ℕ+)
    (h : {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsGibbsState (criticalBeta N) μ}.Subsingleton) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν := by
  obtain ⟨ν,hν⟩ := exists_gibbs N (criticalBeta N)
  have hf := free_of_unique (ν := ν) (β := criticalBeta N) (fun _ hμ => h hμ hν)
  exact ⟨ν,hf,fun _ hμ => free_unique hμ hf⟩

/-- Exact reduction of the second goal to pairwise equality of all critical
Gibbs laws. Existence and symmetry are supplied by the preceding results. -/
theorem critical_gibbs_state_iff (N : ℕ+) :
    (∃ ν : CriticalState N, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ ↔ μ = ν.val) ↔
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState (criticalBeta N) μ}.Subsingleton := by
  constructor
  · rintro ⟨ν,_,h⟩ μ hμ ρ hρ
    exact ((h μ).mp hμ).trans ((h ρ).mp hρ).symm
  intro h
  obtain ⟨ν,hν⟩ := exists_gibbs N (criticalBeta N)
  have hu : ∀ μ, IsGibbsState (criticalBeta N) μ → μ = ν := fun _ hμ => h hμ hν
  exact ⟨⟨ν,free_of_unique hu⟩, translationInvariant_of_unique hu, fun μ =>
    ⟨hu μ, fun he => he.symm ▸ hν⟩⟩

/-- A scalar formulation of the outstanding Gibbs comparison. -/
theorem gibbs_unique_iff_observe (N : ℕ+) (β : ℝ) :
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton ↔
    ∀ μ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → IsGibbsState β ν →
      ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
        (∫ σ, observe F σ ∂μ.toMeasure) = ∫ σ, observe F σ ∂ν.toMeasure := by
  constructor
  · intro h μ ν hμ hν S F
    rw [h hμ hν]
  · intro h μ hμ ν hν
    exact ext_of_observe (h μ ν hμ hν)

end QFTModel.ONModel3D.StatisticalMechanics
end
