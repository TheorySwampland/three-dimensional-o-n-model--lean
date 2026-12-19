module

public import ONModel3D.StatisticalMechanics.Ising.Box
import NonzeroQFT.BalancedLowerActual

/-! Equality of the two ordering thresholds. Any plus-boundary cluster law
dominates every Gibbs one-point function. Its translates therefore supply a
common lower bound, retained by averaging to a stationary Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Ising

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply coordinate inner_eq_mul mass)
open scoped Topology InnerProductSpace

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorExpectation_one boxExteriorExpectation_zero
    plusBoxBonds mem_plusBoxBonds boxBondTarget boxExpectation localSpin
    abs_boxExteriorExpectation_spin_le_plus plusMagnetizationLimit
    tendsto_boxExpectation_plus_origin plusMagnetizationLimit_nonneg
    plusMagnetizationLimit_eq_zero_of_lt_criticalBeta criticalBeta_eq_sInf_plusMagnetizationLimit)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}

theorem norm_magnetization_eq (ν : ProbabilityMeasure (SpinConfiguration 1)) :
    ‖magnetization ν‖ = |∫ σ, siteProbe 0 σ ∂ν.toMeasure| := by
  rw [norm_coordinate, magnetization_apply]
  rfl

theorem norm_magnetization_le_plus (hβ : 0 ≤ β) (hν : IsGibbsState β ν) :
    ‖magnetization ν‖ ≤ plusMagnetizationLimit β := by
  rw [norm_magnetization_eq]
  exact ge_of_tendsto (tendsto_boxExpectation_plus_origin hβ)
    (Eventually.of_forall fun r => abs_integral_siteProbe_le_plus hβ hν (origin_mem_box r))

/-- A plus cluster dominates arbitrary Gibbs laws at each fixed observation site. -/
theorem exists_plus_cluster (hβ : 0 ≤ β) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration 1), IsGibbsState β ν ∧
      (∫ σ, siteProbe 0 σ ∂ν.toMeasure) = plusMagnetizationLimit β ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration 1), IsGibbsState β μ →
        ∀ x, |∫ σ, siteProbe x σ ∂μ.toMeasure| ≤ ∫ σ, siteProbe x σ ∂ν.toMeasure := by
  obtain ⟨ν,φ,hφ,hν⟩ := CompactSpace.tendsto_subseq (plusLaw β)
  have hg : IsGibbsState β ν := by
    have h := hν.mapClusterPt.of_comp hφ.tendsto_atTop
    exact gibbs_of_volume_cluster (β := β) (b := fun _ _ => (spinEquiv true).val)
      (σ := fun _ _ => spinEquiv true) tendsto_const_nhds eventually_subset_box h
  have ht (x : Site) :
      Tendsto (fun i => ∫ σ, siteProbe x σ ∂(plusLaw β (φ i)).toMeasure)
        atTop (𝓝 (∫ σ, siteProbe x σ ∂ν.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (siteProbe x)).tendsto _).comp hν
  refine ⟨ν,hg,tendsto_nhds_unique (ht 0)
    ((tendsto_plusLaw_origin hβ).comp hφ.tendsto_atTop), ?_⟩
  intro μ hμ x
  apply ge_of_tendsto (ht x)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_subset_box {x})] with i hi
  have hx := hi (Finset.mem_singleton_self x)
  rw [plusLaw_integral β hx]
  exact abs_integral_siteProbe_le_plus hβ hμ hx

theorem integral_shift_siteProbe (ν : ProbabilityMeasure (SpinConfiguration 1)) (a x : Site) :
    (∫ σ, siteProbe x σ ∂(translate a ν).toMeasure) =
      ∫ σ, siteProbe (a+x) σ ∂ν.toMeasure :=
  integral_translate a ν (siteProbe x).continuous

/-- The positive-boundary value is attained by a translation-invariant Gibbs
state. The maximizing construction does not assume that all Gibbs laws are stationary. -/
theorem exists_stationary_plus (hβ : 0 ≤ β) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration 1), IsTranslationInvariant ν ∧ IsGibbsState β ν ∧
      (∫ σ, siteProbe 0 σ ∂ν.toMeasure) = plusMagnetizationLimit β := by
  obtain ⟨ν,hg,ho,hmax⟩ := exists_plus_cluster hβ
  have hl (a : Site) : plusMagnetizationLimit β ≤
      ∫ σ, siteProbe 0 σ ∂(translate a ν).toMeasure := by
    have h := hmax (translate (-a) ν) (gibbs_translate hg (-a)) a
    rw [integral_shift_siteProbe, neg_add_cancel, ho] at h
    rw [integral_shift_siteProbe, add_zero]
    exact (le_abs_self _).trans h
  obtain ⟨μ,ht,hμ,hm⟩ := exists_translationInvariant_gibbs_of_lower_bound hg (siteProbe 0) hl
  have hu := norm_magnetization_le_plus hβ hμ
  rw [norm_magnetization_eq] at hu
  exact ⟨μ,ht,hμ,le_antisymm ((le_abs_self _).trans hu) hm⟩

/-- Identify the bulk maximum with the exact pinned plus-boundary convention. -/
theorem spontaneousMagnetization_eq_plus (hβ : 0 ≤ β) :
    spontaneousMagnetization 1 β = plusMagnetizationLimit β := by
  obtain ⟨ν,_,hg,he⟩ := exists_maximizer 1 β
  obtain ⟨μ,ht,hμ,hm⟩ := exists_stationary_plus hβ
  apply le_antisymm (he ▸ norm_magnetization_le_plus hβ hg)
  have hu := norm_magnetization_le ht hμ
  rw [norm_magnetization_eq, hm, abs_of_nonneg (plusMagnetizationLimit_nonneg hβ)] at hu
  exact hu

/-- The two definitions differ on the allowed temperature range at zero.
The pinned subcritical theorem rules out a positive plus magnetization there. -/
theorem criticalBeta_one : criticalBeta 1 = Ising3D.criticalBeta := by
  change criticalBeta 1 = ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta
  rw [criticalBeta_eq_sInf, criticalBeta_eq_sInf_plusMagnetizationLimit]
  congr 1
  ext β
  constructor
  · rintro ⟨hβ,hm⟩
    exact ⟨hβ.le, (spontaneousMagnetization_eq_plus hβ.le) ▸ hm⟩
  · rintro ⟨hβ,hm⟩
    have hp : 0 < β := by
      rcases hβ.eq_or_lt with h | h
      · subst β
        exact False.elim (hm.ne' (plusMagnetizationLimit_eq_zero_of_lt_criticalBeta le_rfl
          ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_pos))
      · exact h
    exact ⟨hp, hm.trans_eq (spontaneousMagnetization_eq_plus hβ).symm⟩

theorem criticalBeta_one_pos : 0 < criticalBeta 1 := by
  rw [criticalBeta_one]
  exact ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_pos

theorem spontaneousMagnetization_one_critical :
    spontaneousMagnetization 1 (criticalBeta 1) = 0 := by
  rw [spontaneousMagnetization_eq_plus criticalBeta_one_pos.le, criticalBeta_one]
  exact IsingI.plusMagnetization_zero

/-- Apply the pinned Ising theorem only after identifying the temperature and
transporting the complete DLR property, with no symmetry restriction. -/
theorem critical_gibbs_unique :
    {μ : ProbabilityMeasure (SpinConfiguration 1) | IsGibbsState (criticalBeta 1) μ}.Subsingleton := by
  intro μ hμ ν hν
  rw [criticalBeta_one] at hμ hν
  exact lawEquiv.injective (IsingI.Gibbs.unique
    ((gibbs_iff μ _).mp hμ) ((gibbs_iff ν _).mp hν))

/-- The exact one-component specialization of the first goal. -/
theorem exists_unique_critical_free_state_one :
    ∃! ν : ProbabilityMeasure (SpinConfiguration 1), IsFreeBoundaryState (criticalBeta 1) ν :=
  exists_unique_critical_free_state_of_gibbs_unique 1 critical_gibbs_unique

/-- The exact one-component specialization of the second goal. -/
theorem exists_unique_critical_gibbs_state_one :
    ∃ ν : CriticalState 1, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration 1), IsGibbsState (criticalBeta 1) μ ↔ μ = ν.val :=
  (critical_gibbs_state_iff 1).mpr critical_gibbs_unique

end QFTModel.ONModel3D.StatisticalMechanics.Ising
end
