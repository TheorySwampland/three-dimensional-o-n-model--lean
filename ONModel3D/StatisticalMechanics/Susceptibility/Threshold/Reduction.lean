module

public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Free

/-! Compare the free and stationary divergence sets before taking their infima.
The free test ranges over nonnegative inverse temperatures. Its value at zero
is settled by summability of the independent spin law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold

open MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold

theorem free_eq :
    {β : ℝ | 0 ≤ β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration 2),
      IsFreeBoundaryState β ν ∧ ¬ Summable (correlation ν)} = freeDivergence :=
  QuantumFieldTheory.SpinField.NonGaussian.Threshold.divergence_eq

theorem stationary_eq : divergenceSet 2 = freeDivergence := by
  rw [freeDivergence_eq]
  exact Set.ext fun _ => Common.divergence_iff (by decide)

theorem stationary_eq_Ici : divergenceSet 2 = Set.Ici betaChi :=
  stationary_eq.trans freeDivergence_eq_Ici

/-- The closed interval left over by the two known threshold comparisons
is exactly the set where susceptibility diverges without magnetization. -/
theorem disordered_eq_Icc :
    {β : ℝ | β ∈ divergenceSet 2 ∧ spontaneousMagnetization 2 β = 0} =
      Set.Icc betaChi (criticalBeta 2) := by
  ext β
  simp only [stationary_eq_Ici, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Icc]
  refine and_congr_right fun hχ => ?_
  have hb := betaChi_pos.trans_le hχ
  exact ⟨fun hm => le_of_not_gt fun h => ((ordered_two_iff hb).mpr h).ne' hm,
    zero_two_of_le hb⟩

/-- In the exact statement, the only inequality left to prove is
`criticalBeta 2 ≤ betaChi`. -/
theorem xy_thresholds_iff :
    (0 < criticalBeta 2 ∧
    sInf {β : ℝ | 0 ≤ β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration 2),
      IsFreeBoundaryState β ν ∧ ¬ Summable (correlation ν)} = criticalBeta 2 ∧
    sInf (divergenceSet 2) = criticalBeta 2 ∧
    ∀ β : ℝ, 0 < β → (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β)) ↔
      criticalBeta 2 ≤ betaChi := by
  rw [free_eq, stationary_eq]
  constructor
  · exact fun h => h.2.1.ge
  intro h
  have he := le_antisymm betaChi_le_critical h
  exact ⟨phase_diagram_two.1, he, he, fun _ hb => ordered_two_iff hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold
