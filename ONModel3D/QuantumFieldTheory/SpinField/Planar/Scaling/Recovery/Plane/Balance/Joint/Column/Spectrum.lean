module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Basic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Basic

/-! The real rectangular singular value decomposition gives a
rank-one expansion with contractive factors and total mass equal
to the trace norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

private theorem mass_eq_sum_singular (M : Matrix I J ℝ) :
    mass M = ∑ i, Schatten.singular M i := by
  rw [mass,← conjTranspose_eq_transpose_of_trivial M,CFC.sqrt_eq_cfc,
    cfc_nnreal_eq_real _ _ (posSemidef_conjTranspose_mul_self M).nonneg,
    (isHermitian_conjTranspose_mul_self M).cfc_eq,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
    Matrix.one_mul,Matrix.trace_diagonal]
  simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq,Schatten.singular,Real.sqrt]

theorem spectrum (M : Matrix I J ℝ) :
    ∃ (c : J → ℝ) (u : J → I → ℝ) (v : J → J → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = mass M ∧
      (∀ i, ∑ j, (u i j)^2 ≤ 1) ∧ (∀ i, ∑ j, (v i j)^2 ≤ 1) ∧
      M = ∑ i, c i • vecMulVec (u i) (v i) := by
  obtain ⟨u,v,hu,hv,he,_⟩ := Schatten.exists_svd M
  refine ⟨Schatten.singular M,u,v,Schatten.singular_nonneg M,(mass_eq_sum_singular M).symm,
    ?_,?_,he⟩
  · intro i
    simpa only [dotProduct,pow_two] using hu.self_le i
  · intro i
    simpa only [dotProduct,pow_two] using hv.self_le i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
