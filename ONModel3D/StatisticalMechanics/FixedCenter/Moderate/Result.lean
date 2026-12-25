module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ScalarDiagram
public import ONModel3D.StatisticalMechanics.Prism.SamplingCriterion
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Result

/-! Free cubes at the fixed origin for at least twelve spin components,
research/critical-state/work/moderate.md. The limit exists along all integer
half-widths at every temperature of zero magnetization, in particular at the
critical point. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram

theorem free_of_zero_of_moderate {N : ℕ+} {β : ℝ} (hN : 12 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let c : Fin N := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hca : c ≠ a := by simp [a, c, Fin.ext_iff]
  have hcb : c ≠ b := by simp [b, c, Fin.ext_iff]
  have hA := Moderate.Anisotropy.anisotropyBound hβ hab hca hcb
  have hV := Moderate.Variance.varianceBound hβ hab hca hcb
    (Moderate.Sweep.sweepBound hβ hab hca hcb)
    (Moderate.Record.predictionBound hβ hab)
    (Moderate.Record.tailBound hβ hab) hA
  exact Moderate.Closure.free_of_bounds hN hβ hz hab
    (Moderate.Pressure.pressureBound (by omega) hβ hz hab hca hcb hV hA)
    (Moderate.Exchange.exchangeBound _)

theorem exists_unique_critical_free_state_of_moderate (N : ℕ+) (hN : 12 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  let h := free_of_zero_of_moderate hN (criticalBeta_pos N) (zero_at_critical_all N)
  ⟨_, h, fun _ hν => free_unique hν h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
