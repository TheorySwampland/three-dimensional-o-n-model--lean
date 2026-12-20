module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Purity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Exchange
import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature

/-! The lower-temperature cluster point is extreme among all Gibbs
states. Apply the actual adjacent-layer exchange estimate to its two
stationary exterior joinings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics

theorem IsLowerLimit.pure {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : IsLowerLimit ν) (hz : ZeroPhase N) : IsPureGibbsState (criticalBeta N) ν :=
  h.pure_of_exchange hz (fun _ ht hs => Tail.Layer.exchange (PhaseDiagram.criticalBeta_pos N) ht hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
