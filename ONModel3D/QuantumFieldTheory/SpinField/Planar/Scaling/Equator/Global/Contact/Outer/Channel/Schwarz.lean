module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Adjoint
public import Mathlib.Analysis.Matrix.Order

/-! Each Kraus operator has a residual after pulling the test back.
The sum of the residual Gram matrices is exactly the Schwarz defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped MatrixOrder

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable (c : Channel A B) (x : Matrix B B ℝ)

theorem schwarz : (c.pull x)ᵀ * c.pull x ≤ c.pull (xᵀ*x) := by
  let y := c.pull x
  have he : (∑ i, (x*c.op i-c.op i*y)ᵀ * (x*c.op i-c.op i*y)) =
      c.pull (xᵀ * x) - yᵀ*y := by
    simp only [transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.mul_sub,
      Finset.sum_sub_distrib]
    have h₁ : (∑ i, (c.op i)ᵀ*xᵀ*x*c.op i) = c.pull (xᵀ*x) := by
      simp only [pull,Matrix.mul_assoc]
    have h₂ : (∑ i, (c.op i)ᵀ*xᵀ*(c.op i*y)) = yᵀ*y := by
      change _ = (c.pull x)ᵀ * y
      rw [← pull_transpose]
      simp only [pull,Matrix.sum_mul,Matrix.mul_assoc]
    have h₃ : (∑ i, yᵀ*(c.op i)ᵀ*(x*c.op i)) = yᵀ*y := by
      change _ = yᵀ*c.pull x
      simp only [pull,Matrix.mul_sum,Matrix.mul_assoc]
    have h₄ : (∑ i, yᵀ*(c.op i)ᵀ*(c.op i*y)) = yᵀ*y := by
      simp only [Matrix.mul_assoc]
      simp_rw [show ∀ i, (c.op i)ᵀ * (c.op i*y) = ((c.op i)ᵀ*c.op i)*y from fun _ =>
        (Matrix.mul_assoc ..).symm]
      rw [← Matrix.mul_sum,← Matrix.sum_mul,c.total,Matrix.one_mul]
    rw [h₂,h₃,h₄]
    simp only [Matrix.mul_assoc] at h₁ ⊢
    rw [h₁,sub_self,sub_zero]
  rw [Matrix.le_iff]
  change (c.pull (xᵀ*x) - yᵀ*y).PosSemidef
  rw [← he]
  exact posSemidef_sum _ fun i _ => by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
