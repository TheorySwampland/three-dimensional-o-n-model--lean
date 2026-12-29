module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Membership in a von Neumann algebra from sums on a total set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sums of operators and their adjoints on a total set determine a limit
in the same von Neumann algebra. -/
theorem mem_of_hasSum {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    {M : VonNeumannAlgebra H} {A : H →L[ℂ] H} {Y : ι → (H →L[ℂ] H)}
    (hy : ∀ i, Y i ∈ M) (he : ∀ x ∈ P, HasSum (fun i => Y i x) (A x))
    (hstar : ∀ x ∈ P, HasSum (fun i => star (Y i) x) (star A x)) : A ∈ M := by
  rw [← M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro B hB
  apply ContinuousLinearMap.ext_on hd
  intro y hyP
  change B (A y) = A (B y)
  have hlinear : innerSL ℂ (B (A y)) = innerSL ℂ (A (B y)) := by
    apply ContinuousLinearMap.ext_on hd
    intro x hxP
    change ⟪B (A y),x⟫_ℂ = ⟪A (B y),x⟫_ℂ
    have hterm (i : ι) : ⟪B (Y i y),x⟫_ℂ = ⟪B y,star (Y i) x⟫_ℂ := by
      rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hB _ (hy i),
        mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have hleft : HasSum (fun i => ⟪B (Y i y),x⟫_ℂ) ⟪B (A y),x⟫_ℂ :=
      ((he y hyP).mapL B).mapL (innerSLFlip ℂ x)
    have hright : HasSum (fun i => ⟪B y,star (Y i) x⟫_ℂ) ⟪B y,star A x⟫_ℂ :=
      (hstar x hxP).mapL (innerSL ℂ (B y))
    rw [funext hterm] at hleft
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      using hleft.unique hright
  exact ext_inner_right ℂ (fun z => DFunLike.congr_fun hlinear z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
