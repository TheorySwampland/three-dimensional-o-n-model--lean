module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ScalarDiagram
public import ONModel3D.StatisticalMechanics.Prism.SamplingCriterion
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly.Result

/-! Fixed-origin limits along all free cubes with five orthogonal coordinate planes.
The zero-magnetization result applies in particular at the critical inverse temperature.
See research/critical-state/work/five.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram

theorem free_of_zero_of_five_planes {N : ℕ+} {β : ℝ} (hN : 10 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) :=
  Five.Assembly.free hN hβ hz

theorem exists_unique_critical_free_state_of_five_planes (N : ℕ+) (hN : 10 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  let h := free_of_zero_of_five_planes hN (criticalBeta_pos N) (zero_at_critical_all N)
  ⟨_, h, fun _ hν => free_unique hν h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
