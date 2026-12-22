module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Free

/-! Free XY at the susceptibility threshold of infrared/scale.md.
Only a one-sided comparison with the onset of magnetization is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem twoPoint_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    twoPoint ν = spinTwoPoint ν := rfl

theorem boxSum_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    boxSum ν = Critical.susceptibility ν := rfl

theorem betaChi_eq : betaChi = PhaseDiagram.Threshold.betaChi :=
  congrArg sInf divergence_eq

theorem betaChi_pos : 0 < betaChi := by
  rw [betaChi_eq]
  exact PhaseDiagram.Threshold.betaChi_pos

theorem betaChi_le_critical : betaChi ≤ criticalBeta 2 := by
  rw [betaChi_eq]
  exact PhaseDiagram.Threshold.betaChi_le_critical

theorem betaChi_bounds : (4 : ℝ) / 11 < betaChi ∧ betaChi ≤ 1.517281 / 3 := by
  refine ⟨betaChi_eq.symm ▸ PhaseDiagram.Threshold.planar_lower,
    betaChi_le_critical.trans ((Walk.criticalBeta_le 2).trans ?_)⟩
  change (1.517281 : ℝ) / 6 * 2 ≤ _
  norm_num

theorem divergence_eq_Ici :
    {β : ℝ | 0 ≤ β ∧ ∃ μ : ProbabilityMeasure (SpinConfiguration 2),
      IsFreeBoundaryState β μ ∧ ¬ Summable (twoPoint μ)} = Set.Ici betaChi := by
  rw [betaChi_eq]
  exact divergence_eq.trans PhaseDiagram.Threshold.freeDivergence_eq_Ici

theorem free_at_chi : IsFreeBoundaryState betaChi (XY.freeState betaChi) :=
  XY.freeState_free betaChi_pos.le

theorem state_at_chi :
    PhaseDiagram.Threshold.BoundaryState betaChi (XY.freeState betaChi) := by
  rw [betaChi_eq]
  exact PhaseDiagram.Threshold.state_at_chi

theorem state_of_free (hν : IsFreeBoundaryState betaChi ν) :
    PhaseDiagram.Threshold.BoundaryState betaChi ν :=
  free_unique hν free_at_chi ▸ state_at_chi

theorem not_summable (hν : IsFreeBoundaryState betaChi ν) :
    ¬ Summable (twoPoint ν) :=
  (state_of_free hν).divergent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
