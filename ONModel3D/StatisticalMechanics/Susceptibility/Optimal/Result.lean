module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Maximum
public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Separate
public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Restore
public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Derivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! At the signed optimum of xy-cft/kelvin/bond.md every positive
coupling admits a decrease. The derivative in this direction is
nonpositive, giving the required sign of the covariance. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open Filter
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g₀ g : Graph I E} {q f : I → ℝ}

theorem change_nonneg (h : Bond.Best g₀ g q f) (e : E) (he : 0 < g.coupling e) :
    0 ≤ Bond.change g q f (g.left e) (g.right e) := by
  classical
  refine neg_nonpos.mp (le_of_tendsto (perturb_deriv g q f e).tendsto_slope_zero_right ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with t ht ht'
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < t from ht).le)
    (sub_nonpos.mpr (perturb_le h e ⟨(show 0 < t from ht).le, (show t < g.coupling e from ht').le⟩))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
