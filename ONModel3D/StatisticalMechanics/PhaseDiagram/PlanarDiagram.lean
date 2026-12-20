module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarClassification
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Cancellation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Resampling

/-! The phase diagram in two components. The conditional law of the
reversed currents lets us splice any two infinite paths on the full
measure event of two-sided convergence. Cancellation identifies the
free and aligned mean energies at every positive inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory

variable {β : ℝ}

namespace XY

open Current.Label

theorem meanBondSum_eq_plus (hβ : 0 < β) :
    meanBondSum (freeState β) = meanBondSum (plusState β) :=
  equal_energy_of_replacements hβ
    (flippedLaw_replacements hβ (flippedLaw_allOrbitAverages hβ.le))

theorem bondLaw_eq_plus (hβ : 0 < β) :
    bondLaw (freeState β) = bondLaw (plusState β) :=
  bondLaw_eq_of_sum hβ (freeState_stationary hβ.le) (freeState_gibbs β) (meanBondSum_eq_plus hβ)

end XY

/-- All clauses of the phase diagram for the planar spin model. -/
theorem phase_diagram_two :
    0 < criticalBeta 2 ∧
    ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
    ∀ β : ℝ, 0 < β →
      spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
      ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
        ClassifiesPhases β phase :=
  phase_diagram_two_iff_equal_energy.mpr fun _ hβ =>
    XY.meanBondSum_eq_plus (lt_trans (by norm_num) hβ)

theorem planarException_empty : planarException = ∅ :=
  phase_diagram_two_iff_empty.mp phase_diagram_two

theorem uniqueIsotropic_two (hβ : 0 < β) : UniqueIsotropic 2 β :=
  (XY.uniqueIsotropic_iff_energy hβ).mpr (XY.meanBondSum_eq_plus hβ)

theorem commonEnergy_two (hβ : 0 < β) : CommonEnergy 2 β :=
  (uniqueIsotropic_two hβ).commonEnergy

theorem ordered_two_iff (hβ : 0 < β) :
    0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β :=
  (phase_diagram_two.2.2 β hβ).2.1

theorem zero_two_of_le (hβ : 0 < β) (hle : β ≤ criticalBeta 2) :
    spontaneousMagnetization 2 β = 0 :=
  le_antisymm (le_of_not_gt fun hp => (not_lt_of_ge hle) ((ordered_two_iff hβ).mp hp))
    (spontaneousMagnetization_mem_Icc _ _).1

namespace XY

theorem free_eq_average (hβ : 0 < β) : freeState β = orthogonalAverage (plusState β) :=
  freeState_eq_average hβ.le (uniqueIsotropic_two hβ)

theorem free_eq_plus_of_le (hβ : 0 < β) (hle : β ≤ criticalBeta 2) :
    freeState β = plusState β :=
  free_eq_plus_of_zero hβ (zero_two_of_le hβ hle) (commonEnergy_two hβ)

/-- This statement is about stationary Gibbs states. It places no symmetry
assumption on the competing state in the internal spin space. -/
theorem stationary_eq_free_of_le (hβ : 0 < β) (hle : β ≤ criticalBeta 2)
    {μ : ProbabilityMeasure (SpinConfiguration 2)} (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : μ = freeState β :=
  (stationary_eq_plus_of_zero hβ (zero_two_of_le hβ hle) (commonEnergy_two hβ) ht hg).trans
    (free_eq_plus_of_le hβ hle).symm

theorem criticalState_pure : IsPureGibbsState (criticalBeta 2) criticalState.val := by
  change IsPureGibbsState _ (freeState _)
  rw [free_eq_plus_of_le (criticalBeta_pos 2) le_rfl]
  exact plus_pure (criticalBeta_nonneg 2)

theorem critical_stationary_unique {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState (criticalBeta 2) μ) :
    μ = criticalState.val :=
  stationary_eq_free_of_le (criticalBeta_pos 2) le_rfl ht hg

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
