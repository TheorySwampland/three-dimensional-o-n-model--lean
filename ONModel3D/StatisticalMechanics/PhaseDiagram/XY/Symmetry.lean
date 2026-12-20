module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.MeanEnergy

/-! No internal symmetry breaking without a first moment in the aligned
two-component state. This removes the zero-radius exception from the
energy criterion for phase classification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem isotropic_plus_of_zero (hβ : 0 ≤ β) (hz : spontaneousMagnetization 2 β = 0) :
    IsIsotropic (plusState β) := by
  apply Sign.isotropic_of_aligned axis (t := fun _ : ℕ => β)
    (Eventually.of_forall fun _ => hβ) eventually_subset_box
    (tendsto_plusLaw hβ eventually_subset_box)
  intro x
  rw [(translationInvariant_iff _).mp (plus_stationary hβ) x,plus_mean hβ,hz,zero_smul]

theorem stabilizer_plus (hβ : 0 ≤ β) : StabilizerInvariant (plusState β) :=
  (stabilizer_plus_iff hβ).mpr (isotropic_plus_of_zero hβ)

theorem classification_iff_isotropic (hβ : 0 ≤ β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔ UniqueIsotropic 2 β :=
  classification_iff_unique_isotropic_of_pure (plus_ergodic hβ) (plus_pure hβ) (stabilizer_plus hβ)

theorem classification_iff_energy (hβ : 0 < β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔
    meanBondSum (freeState β) = meanBondSum (plusState β) :=
  (classification_iff_isotropic hβ.le).trans (uniqueIsotropic_iff_energy hβ)

theorem classification_iff_free_average (hβ : 0 < β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔ freeState β = orthogonalAverage (plusState β) :=
  (classification_iff_isotropic hβ.le).trans (uniqueIsotropic_iff_free_average hβ)

theorem free_eq_plus_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization 2 β = 0)
    (he : CommonEnergy 2 β) : freeState β = plusState β :=
  ((uniqueIsotropic_iff_free_average hβ).mp ((uniqueIsotropic_iff_commonEnergy hβ).mpr he)).trans
    (orthogonalAverage_eq_self (isotropic_plus_of_zero hβ.le hz))

theorem stationary_eq_plus_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization 2 β = 0)
    (he : CommonEnergy 2 β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    ν = plusState β :=
  eq_plus_of_bonds hβ hg (isotropic_plus_of_zero hβ.le hz)
    (bond_eq_of_sum hβ.le ht hg (he ν _ ht hg (plus_stationary hβ.le) (plus_gibbs β)))

theorem countable_classification_exceptions :
    {β : ℝ | 0 < β ∧ ¬ ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase}.Countable := by
  apply countable_isotropic_exceptions.mono
  intro β h
  exact ⟨h.1,fun hu => h.2 ((classification_iff_isotropic h.1.le).mpr hu)⟩

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
