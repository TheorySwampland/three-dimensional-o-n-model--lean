module

public import Mathlib.Analysis.Matrix.Order

/-! Row blocks of a Euclidean contraction are contractions,
and the Gram pairing of stacked matrices is a sum of block pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def stack (A : J → Matrix I I ℝ) : Matrix (J × I) I ℝ :=
  of fun x i => A x.1 x.2 i

private def rowBlock (A : Matrix (J × I) I ℝ) (j : J) : Matrix I I ℝ :=
  A.submatrix (Prod.mk j) id

omit [DecidableEq I] [DecidableEq J] in
private theorem stack_gram (A B : J → Matrix I I ℝ) :
    (stack A)ᵀ * stack B = ∑ j, (A j)ᵀ * B j := by
  ext i k
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem stack_rowBlock (A : Matrix (J × I) I ℝ) : stack (rowBlock A) = A := by
  ext x i
  rfl

private theorem rowBlock_contraction {A : Matrix (J × I) I ℝ} (hA : ‖A‖ ≤ 1) (j : J) :
    ‖rowBlock A j‖ ≤ 1 := by
  let E : Matrix I (J × I) ℝ := (1 : Matrix (J × I) (J × I) ℝ).submatrix (Prod.mk j) id
  have hE (B : Matrix (J × I) I ℝ) : E*B = rowBlock B j := by
    simpa only [E,rowBlock,Equiv.refl_symm,Equiv.coe_refl,Function.id_comp] using
      one_submatrix_mul (Prod.mk j) (Equiv.refl (J × I)) B
  have hEE : E*Eᵀ = 1 := by
    rw [hE]
    ext i k
    simp [rowBlock,E,Matrix.one_apply]
  have hEt : ‖Eᵀ‖ ≤ 1 := by
    have hh := l2_opNorm_conjTranspose_mul_self Eᵀ
    rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose,hEE,← sq] at hh
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,← hh,one_pow,← l2_opNorm_toEuclideanCLM,map_one]
    exact ContinuousLinearMap.norm_id_le
  have hEn : ‖E‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial E,l2_opNorm_conjTranspose] at hEt
  rw [← hE]
  exact (l2_opNorm_mul E A).trans ((mul_le_of_le_one_left (norm_nonneg A) hEn).trans hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
