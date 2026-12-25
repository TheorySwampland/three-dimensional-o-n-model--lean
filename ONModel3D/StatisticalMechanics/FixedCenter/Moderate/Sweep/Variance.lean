module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Approximate
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Energy
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Assembly
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Step
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Pairing

/-! The variance bound of one sweep on tables, moderate.md, section 四: the
square inequality, the approximation by readings and the pairing with the estimator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit

variable {I C : Type} {n m : ℕ} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  {V : Visit I C n m} {D : Data I C} {K : ℝ} {ρ : Table I C → ℝ} {floor : I → Table I C → ℝ}

theorem Valid.variance_le (hD : D.Valid) (hρ : Density D ρ floor) (hV : V.Valid D K)
    (hK : 0 ≤ K) : V.VarianceBound D (2 * (16 * (K + 1))) :=
  hV.variance_bound hD (square_bound hD)
    (solve_bound hD hρ fun _ _ hκ _ hF _ hε => exists_step hD hρ hκ hF hε)
    (pair_bound hD hV hK)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit
end
