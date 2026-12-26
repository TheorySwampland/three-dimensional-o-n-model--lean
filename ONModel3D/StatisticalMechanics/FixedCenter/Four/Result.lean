module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ScalarDiagram
public import ONModel3D.StatisticalMechanics.Prism.SamplingCriterion
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly.Result

/-! Fixed-origin limits along all integer radii for the ordinary free cube.
Four disjoint coordinate planes suffice at zero spontaneous magnetization.
See research/critical-state/work/four.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram

theorem free_of_zero_of_four_planes {N : ℕ+} {β : ℝ} (hN : 8 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) :=
  Four.Assembly.free hN hβ hz

theorem exists_unique_critical_free_state_of_four_planes (N : ℕ+) (hN : 8 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  let h := free_of_zero_of_four_planes hN (criticalBeta_pos N) (zero_at_critical_all N)
  ⟨_, h, fun _ hν => free_unique hν h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
