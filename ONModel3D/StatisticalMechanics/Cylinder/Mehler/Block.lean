module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Rotation
import Mathlib.Tactic

/-! A unitriangular change of basis separates the two complex Fourier phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] [DecidableEq I]

theorem block_triangular (A B : Matrix I I ℂ) :
    Matrix.fromBlocks 1 0 ((-Complex.I) • (1 : Matrix I I ℂ)) (1 : Matrix I I ℂ) *
      (Matrix.fromBlocks A (-B) B A *
        Matrix.fromBlocks 1 0 (Complex.I • (1 : Matrix I I ℂ)) 1) =
    Matrix.fromBlocks (A - Complex.I • B) (-B) 0 (A + Complex.I • B) := by
  rw [Matrix.fromBlocks_multiply A, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, zero_mul, mul_zero,
    add_zero, zero_add, smul_add, smul_smul, smul_neg, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul, neg_smul, sub_eq_add_neg]
  abel_nf
  trivial

theorem block_det (A B : Matrix I I ℂ) :
    (Matrix.fromBlocks A (-B) B A).det =
      (A + Complex.I • B).det * (A - Complex.I • B).det := by
  have h := congrArg Matrix.det (block_triangular A B)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, one_mul, mul_one, mul_comm] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
