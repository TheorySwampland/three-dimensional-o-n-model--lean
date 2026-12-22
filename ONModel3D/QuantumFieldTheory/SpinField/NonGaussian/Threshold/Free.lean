module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result

/-! The susceptibility threshold uses a free cube limit as a witness.
The phase diagram uses the canonical free law at each temperature.
Their divergence sets agree before taking the infimum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

theorem divergence_eq :
    {β : ℝ | 0 ≤ β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration 2),
      IsFreeBoundaryState β ν ∧ ¬ Summable (spinTwoPoint ν)} =
      PhaseDiagram.Threshold.freeDivergence := by
  ext β
  constructor
  · rintro ⟨hb,ν,hν,hs⟩
    rw [free_unique hν (XY.freeState_free hb)] at hs
    exact ⟨hb,hs⟩
  · exact fun h => ⟨h.1,XY.freeState β,XY.freeState_free h.1,h.2⟩

/-- The endpoint is attained, including when the candidate state is
specified only by local convergence of the entire free cube sequence. -/
theorem free_summable_iff {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hb : 0 ≤ β) (hν : IsFreeBoundaryState β ν) :
    Summable (spinTwoPoint ν) ↔ β < PhaseDiagram.Threshold.betaChi := by
  rw [free_unique hν (XY.freeState_free hb)]
  exact PhaseDiagram.Threshold.free_summable_iff hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
