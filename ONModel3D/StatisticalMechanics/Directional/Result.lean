module

public import ONModel3D.StatisticalMechanics.Directional.Decoder
public import ONModel3D.StatisticalMechanics.Directional.Criterion
public import ONModel3D.StatisticalMechanics.Reduction

/-! Information retained by the same noisy finite alphabet throughout
the argument at a fixed temperature, ising-ii/random.md (1)–(3).
The final equivalence leaves equality of the unconditioned record
laws as a separate input to the original critical Gibbs question. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory InformationTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ}

theorem recovery_of_le_critical (hN : 2 ≤ N.val) (hb : 0 < β) (hl : β ≤ criticalBeta N) :
    ∃ (M : Channel N β) (K : Kernel M.Record (SpinConfiguration N)), IsMarkovKernel K ∧
      (∀ z, M.Regular z → ∀ ρ, M.IsPosterior z ρ → K z = ρ.toMeasure) ∧
      (∀ μ, IsGibbsState β μ → K ∘ₘ (M.reports μ).toMeasure = μ.toMeasure) ∧
      (∀ μ : ProbabilityMeasure (SpinConfiguration N),
        ∀ᵐ z ∂(M.reports μ).toMeasure, ∃! ρ, M.IsPosterior z ρ) ∧
      ∀ μ ν, IsGibbsState β μ → IsGibbsState β ν →
        klDiv (M.reports μ).toMeasure (M.reports ν).toMeasure = klDiv μ.toMeasure ν.toMeasure ∧
        tvDist (M.reports μ).toMeasure (M.reports ν).toMeasure = tvDist μ.toMeasure ν.toMeasure := by
  obtain ⟨M⟩ := channel_of_le_critical hN hl
  obtain ⟨K,hK,hr,hd⟩ := M.decoder hb.le
  exact ⟨M,K,hK,hr,hd,M.ae_unique_posterior hb.le,fun _ _ => M.exact_information hb.le⟩

theorem critical_gibbs_iff_reports (M : Channel N (criticalBeta N)) :
    (∃ ν : CriticalState N, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ ↔ μ = ν.val) ↔
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ →
      M.reports μ = M.reports (isotropicState N (criticalBeta N)) := by
  rw [critical_gibbs_state_iff]
  have href := (isotropicState_spec N (criticalBeta N)).2.1
  constructor
  · exact fun h _ hg => congrArg M.reports (h hg href)
  · intro h μ hg ν hg'
    exact (M.eq_iff_report (criticalBeta_pos N).le hg hg').mpr ((h μ hg).trans (h ν hg').symm)

theorem critical_gibbs_iff_box_variation (M : Channel N (criticalBeta N)) :
    (∃ ν : CriticalState N, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ ↔ μ = ν.val) ↔
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ →
      Tendsto (fun L => M.variation (box L) μ (isotropicState N (criticalBeta N))) atTop (𝓝 0) := by
  rw [critical_gibbs_state_iff]
  have href := (isotropicState_spec N (criticalBeta N)).2.1
  constructor
  · intro h μ hg
    rw [h hg href]
    simp only [Channel.variation,sub_self,max_self,Finset.sum_const_zero]
    exact tendsto_const_nhds
  · intro h μ hg ν hg'
    have he := fun ρ hρ => M.eq_of_variation (criticalBeta_pos N).le hρ href (h ρ hρ)
    exact (he μ hg).trans (he ν hg').symm

theorem exists_unique_critical_free_state_of_reports (M : Channel N (criticalBeta N))
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ →
      M.reports μ = M.reports (isotropicState N (criticalBeta N))) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  exists_unique_critical_free_state_of_gibbs_unique N
    ((critical_gibbs_state_iff N).mp ((critical_gibbs_iff_reports M).mpr h))

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
