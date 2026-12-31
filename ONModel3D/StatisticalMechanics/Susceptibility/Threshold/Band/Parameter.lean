module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Lower

/-! The temperature parameter for proofs on the closed disordered interval.
Only positivity, the numerical bounds and the free boundary phase are carried
over from the susceptibility endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open PhaseDiagram QuantumFieldTheory.SpinField

abbrev Temperature := ↥(Set.Icc PhaseDiagram.Threshold.betaChi (criticalBeta 2))

namespace Temperature

variable (b : Temperature)

abbrev value : ℝ := b.val

theorem pos : 0 < b.value := PhaseDiagram.Threshold.betaChi_pos.trans_le b.property.1

theorem le_critical : b.value ≤ criticalBeta 2 := b.property.2

theorem bounds : (4 : ℝ) / 11 < b.value ∧ b.value ≤ 1.517281 / 3 := by
  refine ⟨PhaseDiagram.Threshold.planar_lower.trans_le b.property.1,
    b.le_critical.trans ((Walk.criticalBeta_le 2).trans ?_)⟩
  change (1.517281 : ℝ) / 6 * 2 ≤ _
  norm_num

theorem state : PhaseDiagram.Threshold.BoundaryState b.value (XY.freeState b.value) :=
  (boundary b.property).state

end Temperature
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
end
