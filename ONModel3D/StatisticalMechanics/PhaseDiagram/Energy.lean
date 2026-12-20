module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure

/-! The mean energy of stationary Gibbs laws is single-valued except
possibly at countably many temperatures. At a single-valued point every
selection yields the same limit from both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β γ : ℝ}

def CommonEnergy (N : ℕ+) (β : ℝ) : Prop :=
  ∀ μ ν : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant μ → IsGibbsState β μ →
    IsTranslationInvariant ν → IsGibbsState β ν → meanBondSum μ = meanBondSum ν

private def energyGap (N : ℕ+) (β : ℝ) : Set ℝ :=
  {t | ∃ μ ν : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
    IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ t ∈ Set.Ioo (meanBondSum μ) (meanBondSum ν)}

private theorem energyGap_disjoint (N : ℕ+) (h : β < γ) :
    Disjoint (energyGap N β) (energyGap N γ) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨_,ν,_,_,hs,hf,_,ht⟩ ⟨μ,_,hr,hg,_,_,hu,_⟩
  exact (meanBondSum_mono h hs hf hr hg).not_gt (hu.trans ht)

theorem countable_energy_exceptions (N : ℕ+) : {β | ¬ CommonEnergy N β}.Countable := by
  apply Set.PairwiseDisjoint.countable_of_isOpen (s := energyGap N)
  · intro β _ γ _ hne
    rcases hne.lt_or_gt with h | h
    · exact energyGap_disjoint N h
    · exact (energyGap_disjoint N h).symm
  · intro β _
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨μ,ν,ht,hg,hs,hf,hu⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds hu) fun u h => ⟨μ,ν,ht,hg,hs,hf,h⟩
  · intro β h
    change ¬ CommonEnergy N β at h
    unfold CommonEnergy at h
    push Not at h
    obtain ⟨μ,ν,ht,hg,hs,hf,hne⟩ := h
    rcases hne.lt_or_gt with h | h
    · obtain ⟨t,hl,hu⟩ := exists_between h
      exact ⟨t,μ,ν,ht,hg,hs,hf,hl,hu⟩
    · obtain ⟨t,hl,hu⟩ := exists_between h
      exact ⟨t,ν,μ,hs,hf,ht,hg,hl,hu⟩

theorem CommonEnergy.tendsto (he : CommonEnergy N β)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hs : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (ht : Tendsto t l (𝓝 β))
    (hu : ∀ᶠ i in l, IsTranslationInvariant (u i) ∧ IsGibbsState (t i) (u i)) :
    Tendsto (fun i => meanBondSum (u i)) l (𝓝 (meanBondSum ν)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hl : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  have hm := (isClosed_stationary_gibbs_graph N).mem_of_tendsto
    ((ht.mono_left hU).prodMk_nhds hl) (hu.filter_mono hU)
  rw [← he _ ν hm.1 hm.2 hs hg]
  exact ((continuous_meanBondSum N).tendsto _).comp hl


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
