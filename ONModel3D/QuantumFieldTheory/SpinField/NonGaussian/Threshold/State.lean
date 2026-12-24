module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Free

/-! Free XY on the phase boundary of infrared/scale.md: zero magnetization
and a divergent susceptibility. The susceptibility threshold is one instance.
Only a one-sided comparison with the onset of magnetization is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

/-- The free state has zero magnetization and a divergent susceptibility.
The temperatures of this kind form an interval starting at `betaChi`. -/
class IsBoundaryPhase (β : ℝ) : Prop where
  state : PhaseDiagram.Threshold.BoundaryState β (XY.freeState β)

namespace Threshold

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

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

instance : IsBoundaryPhase betaChi := ⟨state_at_chi⟩

/-- Zero magnetization and a divergent susceptibility suffice at any
positive inverse temperature. -/
theorem boundaryPhase_of_divergent (hb : 0 < β) (hm : spontaneousMagnetization 2 β = 0)
    (hν : IsFreeBoundaryState β ν) (hs : ¬ Summable (twoPoint ν)) : IsBoundaryPhase β := by
  have he := XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)
  rw [free_unique hν (XY.freeState_free hb.le),he] at hs
  exact ⟨he ▸ PhaseDiagram.Threshold.boundary_state (by decide)
    ((PhaseDiagram.Threshold.unbounded_iff (by decide)).mpr ⟨hb,hs⟩) hm⟩

variable [IsBoundaryPhase β]

theorem beta_pos : 0 < β := IsBoundaryPhase.state.pos

theorem free_boundary : IsFreeBoundaryState β (XY.freeState β) :=
  XY.freeState_free beta_pos.le

theorem state_of_free (hν : IsFreeBoundaryState β ν) :
    PhaseDiagram.Threshold.BoundaryState β ν :=
  free_unique hν free_boundary ▸ IsBoundaryPhase.state

theorem not_summable (hν : IsFreeBoundaryState β ν) :
    ¬ Summable (twoPoint ν) :=
  (state_of_free hν).divergent

end Threshold
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
