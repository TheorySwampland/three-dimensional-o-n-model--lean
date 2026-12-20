module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkAverage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw

/-! The stationary law of the independent red and blue currents, their
numbered copies and local matchings has finite Palm mass. The remaining
energy question is exactly the vanishing of its signed Palm integral. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped ENNReal

variable {β : ℝ}

theorem networkLaw_outgoing_finite (hβ : 0 ≤ β) :
    (∑' i, (networkLaw hβ).toMeasure (outgoing i)) < ∞ :=
  outgoing_finite_of_pairLaw (networkLaw_stationary hβ) hβ (networkLaw_readPair hβ)

theorem networkLaw_allOrbitAverages (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, AllOrbitAverages ω :=
  ae_allOrbitAverages (networkLaw_stationary hβ) (networkLaw_valid hβ)
    (networkLaw_outgoing_finite hβ)

theorem networkLaw_rootReading (hβ : 0 ≤ β) :
    Integrable rootReading (Palm.measure (networkLaw hβ).toMeasure outgoing) ∧
      (∫ p, rootReading p ∂Palm.measure (networkLaw hβ).toMeasure outgoing) =
        β * (meanBondSum (plusState β) - meanBondSum (freeState β)) :=
  ⟨integrable_rootReading (networkLaw_outgoing_finite hβ),
    (integral_rootReading_eq_excess (networkLaw_stationary hβ) hβ (networkLaw_readPair hβ)).trans
      (pairLaw_excess hβ 0).2⟩

theorem equal_energy_iff_rootReading (hβ : 0 < β) :
    meanBondSum (freeState β) = meanBondSum (plusState β) ↔
      (∫ p, rootReading p ∂Palm.measure (networkLaw hβ.le).toMeasure outgoing) = 0 := by
  rw [equal_energy_iff_excess hβ 0,integral_rootReading_eq_excess
    (networkLaw_stationary hβ.le) hβ.le (networkLaw_readPair hβ.le)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
