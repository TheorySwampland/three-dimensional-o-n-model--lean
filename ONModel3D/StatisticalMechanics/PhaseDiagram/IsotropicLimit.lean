module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.OrbitClassification
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import ONModel3D.StatisticalMechanics.Window

/-! Periodic volumes converge as soon as the translation- and orthogonally
invariant Gibbs law at the target inverse temperature is unique. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {t : ι → ℝ}
  {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
  {p : ∀ i, Site →+ T i}

def isotropicState (N : ℕ+) (β : ℝ) : ProbabilityMeasure (SpinConfiguration N) :=
  orthogonalAverage (exists_translationInvariant_gibbs N β).choose

theorem isotropicState_spec (N : ℕ+) (β : ℝ) :
    IsTranslationInvariant (isotropicState N β) ∧ IsGibbsState β (isotropicState N β) ∧
      IsIsotropic (isotropicState N β) :=
  ⟨stationary_orthogonalAverage (exists_translationInvariant_gibbs N β).choose_spec.1,
   gibbs_orthogonalAverage (exists_translationInvariant_gibbs N β).choose_spec.2,
   isotropic_orthogonalAverage _⟩

theorem isClosed_isotropic (N : ℕ+) :
    IsClosed {ν : ProbabilityMeasure (SpinConfiguration N) | IsIsotropic ν} := by
  simp only [IsIsotropic, Set.ofPred_forall]
  exact isClosed_iInter fun U => isClosed_eq (continuous_rotateLaw U) continuous_id

theorem UniqueIsotropic.eq (h : UniqueIsotropic N β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hi : IsIsotropic ν) :
    ν = isotropicState N β :=
  h ⟨ht,hg,hi⟩ (isotropicState_spec N β)

theorem UniqueIsotropic.average_eq (h : UniqueIsotropic N β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    orthogonalAverage ν = isotropicState N β :=
  h.eq (stationary_orthogonalAverage ht) (gibbs_orthogonalAverage hg)
    (isotropic_orthogonalAverage ν)

theorem UniqueIsotropic.tendsto (h : UniqueIsotropic N β)
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (ht : Tendsto t l (𝓝 β))
    (hu : ∀ᶠ i in l, IsTranslationInvariant (u i) ∧ IsGibbsState (t i) (u i) ∧ IsIsotropic (u i)) :
    Tendsto u l (𝓝 (isotropicState N β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hv := hu.filter_mono hU
  exact h.eq ((isClosed_translationInvariant N).mem_of_tendsto hlim (hv.mono fun _ hi => hi.1))
    (gibbs_of_tendsto (ht.mono_left hU) hlim (hv.mono fun _ hi => hi.2.1))
    ((isClosed_isotropic N).mem_of_tendsto hlim (hv.mono fun _ hi => hi.2.2))

theorem UniqueIsotropic.continuousAt (h : UniqueIsotropic N β) :
    ContinuousAt (isotropicState N) β :=
  h.tendsto tendsto_id (Eventually.of_forall fun b => isotropicState_spec N b)

theorem UniqueIsotropic.tendsto_torus (h : UniqueIsotropic N β)
    (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun i => torusState N (t i) (p i)) l (𝓝 (isotropicState N β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  obtain ⟨hs,hg⟩ := gibbs_of_torus_cluster ht hp hμ
  exact h.eq hs hg ((isClosed_isotropic N).mem_of_mapClusterPt hμ
    (Eventually.of_forall fun i => rotate_torusState (t i) (p i)))

theorem UniqueIsotropic.torus_window (h : UniqueIsotropic N β)
    (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (Λ : Finset Site) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ F : Pattern N Λ → ℝ, Measurable F → (∀ η, ‖F η‖ ≤ C) →
      ‖(∫ σ, F (fun k => σ k.val) ∂(torusState N (t i) (p i)).toMeasure) -
        (∫ σ, F (fun k => σ k.val) ∂(isotropicState N β).toMeasure)‖ < ε := by
  apply eventually_forall_window ht (h.tendsto_torus ht hp) _
    (resamplesWindow_of_gibbs (isotropicState_spec N β).2.1 Λ) C hε
  filter_upwards [hp (neighborhood Λ ∪ Λ)] with i hi F
  exact integral_resample_torus _ hi F

theorem UniqueIsotropic.tendsto_average (h : UniqueIsotropic N β)
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (ht : Tendsto t l (𝓝 β))
    (hu : ∀ᶠ i in l, IsTranslationInvariant (u i) ∧ IsGibbsState (t i) (u i)) :
    Tendsto (fun i => orthogonalAverage (u i)) l (𝓝 (isotropicState N β)) :=
  h.tendsto ht (hu.mono fun _ hi => ⟨stationary_orthogonalAverage hi.1,
    gibbs_orthogonalAverage hi.2,isotropic_orthogonalAverage _⟩)


theorem isotropic_of_free_cluster (σ : ℕ → SpinConfiguration N)
    (hc : MapClusterPt ν atTop (fun r => volumeLaw β (box r) 0 (σ r))) :
    IsIsotropic ν := by
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  intro V
  apply rotate_free_limit V (r := id) (t := fun _ => β) (l := U)
  intro S F
  exact (tendsto_iff_observe.mp hu S F).congr' ((eventually_integral_free β σ S F).filter_mono hU)

/-- The only possible stationary free limit is the isotropic state. The
left side concerns ordinary cubes at the fixed origin, with all radii. -/
theorem UniqueIsotropic.free_iff_stationary_cluster (h : UniqueIsotropic N β)
    (σ : ℕ → SpinConfiguration N) :
    IsFreeBoundaryState β (isotropicState N β) ↔
      ∀ μ, MapClusterPt μ atTop (fun r => volumeLaw β (box r) 0 (σ r)) →
        IsTranslationInvariant μ := by
  rw [isFreeBoundaryState_iff_tendsto β _ σ]
  constructor
  · intro hu μ hμ
    have he : μ = isotropicState N β := eq_of_nhds_neBot (ClusterPt.mono hμ hu)
    exact he.symm ▸ (isotropicState_spec N β).1
  · intro hs
    apply tendsto_nhds_of_unique_mapClusterPt
    intro μ hμ
    exact h.eq (hs μ hμ) (gibbs_of_volume_cluster (β := β)
      tendsto_const_nhds eventually_subset_box hμ) (isotropic_of_free_cluster σ hμ)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
