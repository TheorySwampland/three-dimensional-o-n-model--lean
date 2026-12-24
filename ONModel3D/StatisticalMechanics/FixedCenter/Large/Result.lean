module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Closure
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ScalarDiagram

/-! Free cubes at the fixed origin for at least 852 spin components,
uniform-phase-diagram/center/enlarge.md, lines 19–29. The limit exists along
all integer half-widths at every temperature of zero magnetization, in
particular at the critical point. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram

theorem free_of_zero_of_large {N : ℕ+} {β : ℝ} (hN : 852 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  have hij : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact Large.free_of_frequency hN hβ hz hij
    (Large.Spectrum.frequencyBound (by omega) hβ hz hij)

theorem exists_unique_critical_free_state_of_large (N : ℕ+) (hN : 852 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  let h := free_of_zero_of_large hN (criticalBeta_pos N) (zero_at_critical_all N)
  ⟨_, h, fun _ hν => free_unique hν h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
