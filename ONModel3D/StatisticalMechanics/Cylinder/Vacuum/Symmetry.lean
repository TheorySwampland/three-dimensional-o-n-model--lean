module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Smooth
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Symmetry of the kernel extends from continuous waves by density in
the layer Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem symmetric (N L : ℕ+) (β : ℝ) : (T N L β).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪T N L β x, y⟫_ℂ = ⟪x, T N L β y⟫_ℂ
  refine (lift_dense N L).induction_on x ?_ fun f => ?_
  · exact isClosed_eq ((T N L β).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  refine (lift_dense N L).induction_on y ?_ fun g => ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (T N L β).continuous)
  rw [T_lift, T_lift, inner_lift, inner_lift]
  exact ((hermitian N L β).dot_op_left f g).symm

theorem selfAdjoint (N L : ℕ+) (β : ℝ) : IsSelfAdjoint (T N L β) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric N L β)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
