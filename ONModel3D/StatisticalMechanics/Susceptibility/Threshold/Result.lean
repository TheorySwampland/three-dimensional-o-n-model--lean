module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reduction
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Exclusion

/-! In a nonempty open interval between the two thresholds one can
choose a common regular temperature for all the box tests. Its free
state would satisfy the excluded combination of estimates. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold

open MeasureTheory PhaseDiagram

theorem critical_le_betaChi : criticalBeta 2 ≤ PhaseDiagram.Threshold.betaChi := by
  apply le_of_not_gt
  intro hgap
  have hχ := PhaseDiagram.Threshold.betaChi_pos
  obtain ⟨β,hβ,hreg⟩ := Response.exists_regular hχ.le hgap Response.Window.family_test
  exact Band.no_regular ⟨β,hβ.1.le,hβ.2.le⟩ (hχ.trans hgap).le hreg

/-- In three dimensions the free and stationary XY susceptibilities
start diverging at the onset of spontaneous magnetization. -/
theorem xy_thresholds :
    0 < criticalBeta 2 ∧
    sInf {β : ℝ | 0 ≤ β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration 2),
      IsFreeBoundaryState β ν ∧ ¬ Summable (correlation ν)} = criticalBeta 2 ∧
    sInf (divergenceSet 2) = criticalBeta 2 ∧
    ∀ β : ℝ, 0 < β → (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) :=
  xy_thresholds_iff.mpr critical_le_betaChi

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold
