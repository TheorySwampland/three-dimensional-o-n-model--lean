module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Result
public import ONModel3D.StatisticalMechanics.Prism.SamplingCriterion

/-! The free cubes at zero magnetization once the frequency comparison is
known, uniform-phase-diagram/center/decay.md, lines 61–86, and enlarge.md,
lines 19–29. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open PhaseDiagram

variable {N : ℕ+} {β : ℝ}

theorem free_of_frequency (hN : 852 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) {i j : Fin N} (hij : i ≠ j)
    (hf : FrequencyBound β i j) : IsFreeBoundaryState β (isotropicState N β) :=
  Prism.free_of_secant (k := 0) hβ hz (Cylinder.rate_of_bounds hij hβ
    (Charge.hasRate hβ.le hij) (Charge.rateBounded hβ.le hij) hf
    (Charge.chargeBound hN hβ.le hij) 0)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
