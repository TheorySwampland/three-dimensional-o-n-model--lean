module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Schwarz
import UniqueCFT.Entropy.MatrixTraceRestriction

/-! The matrix Schwarz inequality bounds the action on each Euclidean vector.
The total effect recombines the squared norms with no dimension loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

omit [DecidableEq A] [DecidableEq B] in
private theorem gram (R : Matrix B A ℝ) (v : A → ℝ) :
    v ⬝ᵥ ((Rᵀ * R) *ᵥ v) = ∑ b, (R *ᵥ v) b ^ 2 := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,sq]

theorem pull_norm_le (c : Channel A B) (x : Matrix B B ℝ) : ‖c.pull x‖ ≤ ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
  have hs := (Matrix.le_iff.mp (c.schwarz x)).dotProduct_mulVec_nonneg v.ofLp
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,gram] at hs
  refine hs.trans ?_
  have hb : c.pull (xᵀ*x) = ∑ i, (x*c.op i)ᵀ * (x*c.op i) := by
    simp only [pull,transpose_mul,Matrix.mul_assoc]
  have ht : (∑ i, v.ofLp ⬝ᵥ (((c.op i)ᵀ * c.op i) *ᵥ v.ofLp)) = ∑ i, v i ^ 2 := by
    rw [← dotProduct_sum,← Matrix.sum_mulVec,c.total,one_mulVec]
    simp only [dotProduct,sq]
  rw [hb,Matrix.sum_mulVec,dotProduct_sum,← ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [gram,gram]
  simp only [← Matrix.mulVec_mulVec]
  exact UniqueCFT.Entropy.Mutual.sq_mulVec_le x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
