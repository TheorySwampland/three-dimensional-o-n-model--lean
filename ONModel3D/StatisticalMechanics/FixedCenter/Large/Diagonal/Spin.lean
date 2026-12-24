module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Result

/-! The local lower bound for every number of components from two on,
uniform-phase-diagram/arm/lift.md, (1), with the circle system supplied by
uniform-phase-diagram/arm/diagonal.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

/-- The lower bound for the system with `N` components. -/
theorem spin_bound (N : ℕ+) : Lift.SpinBound N := Lift.spin_bound circle_bound N

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
