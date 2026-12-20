module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Event
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueVisitBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeOrder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopCancellation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkCoin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceJoin

/-! Cancellation of the signed count in the two magnetization regimes.
At zero magnetization a single infinite orbit has probability zero. In
the ordered regime the event of multiple infinite orbits has positive
probability, and both colour means are unchanged upon conditioning on it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ}

theorem equal_energy_of_replacements (hβ : 0 < β)
    (hchange : ∀ᵐ ω ∂(flippedLaw hβ.le).toMeasure, ∀ ω',
      IsReplacement ω ω' → AllOrbitAverages ω') :
    meanBondSum (freeState β) = meanBondSum (plusState β) := by
  have hz := networkLaw_multiple_orbitAverage_zero hβ.le
    (flippedLaw_common_of_replacements hβ.le joinsTails_replacement hchange)
  rcases (spontaneousMagnetization_mem_Icc 2 β).1.eq_or_lt with hm | hm
  · exact equal_energy_of_no_single hβ (ae_no_single_infinite_of_zero hβ.le hm.symm)
      (networkLaw_finiteReference_zero hβ.le) hz
  · exact equal_energy_of_event hβ measurableSet_multipleInfinite
      (fun a => Eventually.of_forall (multipleInfinite_shift a))
      (networkLaw_multiple_pos hβ.le hm)
      (networkLaw_multiple_excess_zero hβ.le (networkLaw_multiple_finiteReference_zero hβ.le) hz)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
