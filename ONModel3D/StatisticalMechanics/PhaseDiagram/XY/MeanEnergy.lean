module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.BondAverage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Left
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Energy

/-! In the planar model the invariant Gibbs law is unique precisely
when the free and aligned mean energies coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem readings_bond_average (μ : ProbabilityMeasure (SpinConfiguration N)) (e : LatticeBond) :
    readings (orthogonalAverage μ) (bondValue N e) = readings μ (bondValue N e) := by
  have he (g : SpinGroup N) :
      (∫ σ, bondValue N e σ ∂(rotateLaw (spinAction g) μ).toMeasure) =
        readings μ (bondValue N e) := by
    rw [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
      (rotateConfig _).measurable.aemeasurable (bondValue N e).continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with σ
    exact (spinAction g).inner_map_map _ _
  rw [readings,orthogonalAverage,integral_mixture _ _ (bondValue N e).continuous]
  simp only [he,integral_const,probReal_univ,one_smul]

theorem meanBondSum_average {μ : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant μ) : meanBondSum (orthogonalAverage μ) = meanBondSum μ := by
  rw [meanBondSum_eq (stationary_orthogonalAverage ht) 0,meanBondSum_eq ht 0]
  exact Finset.sum_congr rfl fun _ _ => readings_bond_average _ _

theorem UniqueIsotropic.commonEnergy (hu : UniqueIsotropic N β) : CommonEnergy N β := by
  intro μ ν ht hg hs hf
  rw [← meanBondSum_average ht,hu.average ht hg hs hf,meanBondSum_average hs]

namespace XY

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem free_le_meanBondSum (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : meanBondSum (freeState β) ≤ meanBondSum μ := by
  have hu : Tendsto freeState (𝓝[<] β) (𝓝 (freeState β)) :=
    (leftContinuous_freeState hβ).mono_left (nhdsWithin_mono β Set.Iio_subset_Iic_self)
  apply le_of_tendsto (((continuous_meanBondSum 2).tendsto _).comp hu)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hβ)] with γ hc hd
  exact meanBondSum_mono hc (freeState_stationary (le_of_lt hd)) (freeState_gibbs γ) ht hg

theorem commonEnergy_iff (hβ : 0 < β) :
    CommonEnergy 2 β ↔ meanBondSum (freeState β) = meanBondSum (plusState β) := by
  refine ⟨fun he => he _ _ (freeState_stationary hβ.le) (freeState_gibbs β)
    (plus_stationary hβ.le) (plus_gibbs β),fun he => ?_⟩
  have h (ν : ProbabilityMeasure (SpinConfiguration 2))
      (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
      meanBondSum ν = meanBondSum (plusState β) :=
    (meanBondSum_le_plus hβ.le ht hg).antisymm (he.symm.trans_le (free_le_meanBondSum hβ ht hg))
  exact fun μ ν ht hg hs hf => (h μ ht hg).trans (h ν hs hf).symm

theorem uniqueIsotropic_iff_commonEnergy (hβ : 0 < β) :
    UniqueIsotropic 2 β ↔ CommonEnergy 2 β :=
  ⟨UniqueIsotropic.commonEnergy,fun he => uniqueIsotropic_of_sum hβ fun μ ht hg =>
    he μ _ ht hg (plus_stationary hβ.le) (plus_gibbs β)⟩

theorem uniqueIsotropic_iff_energy (hβ : 0 < β) :
    UniqueIsotropic 2 β ↔ meanBondSum (freeState β) = meanBondSum (plusState β) :=
  (uniqueIsotropic_iff_commonEnergy hβ).trans (commonEnergy_iff hβ)

theorem uniqueIsotropic_iff_free_average (hβ : 0 < β) :
    UniqueIsotropic 2 β ↔ freeState β = orthogonalAverage (plusState β) := by
  refine ⟨freeState_eq_average hβ.le,fun h => (uniqueIsotropic_iff_energy hβ).mpr ?_⟩
  rw [h,meanBondSum_average (plus_stationary hβ.le)]

theorem countable_isotropic_exceptions : {β : ℝ | 0 < β ∧ ¬ UniqueIsotropic 2 β}.Countable := by
  apply (countable_energy_exceptions 2).mono
  intro β h
  exact fun hc => h.2 ((uniqueIsotropic_iff_commonEnergy h.1).mpr hc)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
