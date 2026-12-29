module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Spectrum

/-! Tensor products and inversion of the same spectral resolution.
The logarithm of the product is the sum of the one-site logarithms
in the prescribed binary order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}

theorem spectral_inv (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    h⁻¹ = spectral d (fun i => (d.val i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  calc
    _ = spectral d d.val * spectral d (fun i => (d.val i)⁻¹) :=
      congrArg (· * _) d.factor
    _ = 1 := by
      rw [spectral_mul]
      have he : (fun i => d.val i * (d.val i)⁻¹) = fun _ => (1:ℝ) :=
        funext fun i => mul_inv_cancel₀ (hd i).ne'
      rw [he,spectral,diagonal_one,Matrix.mul_one,d.right]

def reciprocal (d : Resolution h) (hd : ∀ i, 0 < d.val i) : Resolution h⁻¹ where
  U := d.U
  val i := (d.val i)⁻¹
  nonneg i := inv_nonneg.mpr (hd i).le
  left := d.left
  right := d.right
  factor := spectral_inv d hd

theorem log_reciprocal (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    logarithm (reciprocal d hd) = -logarithm d := by
  simp only [logarithm,reciprocal,spectral,Real.log_inv,← diagonal_neg,Matrix.mul_neg,
    Matrix.neg_mul]

def tensor (d : Resolution h) : Resolution (twice h) where
  U := d.U ⊗ₖ d.U
  val i := d.val i.1 * d.val i.2
  nonneg i := mul_nonneg (d.nonneg i.1) (d.nonneg i.2)
  left := by
    rw [← kroneckerMap_transpose,← mul_kronecker_mul,d.left,one_kronecker_one]
  right := by
    rw [← kroneckerMap_transpose,← mul_kronecker_mul,d.right,one_kronecker_one]
  factor := by
    rw [← diagonal_kronecker_diagonal,← kroneckerMap_transpose,
      ← mul_kronecker_mul,← mul_kronecker_mul,← d.factor]
    rfl

theorem tensor_pos (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    ∀ i, 0 < (tensor d).val i := fun i => mul_pos (hd i.1) (hd i.2)

theorem log_tensor (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    logarithm (tensor d) = lift (logarithm d) := by
  let v := fun i => Real.log (d.val i)
  have he : diagonal (fun i => Real.log ((tensor d).val i)) =
      diagonal v ⊗ₖ (1 : Matrix I I ℝ) + (1 : Matrix I I ℝ) ⊗ₖ diagonal v := by
    rw [← diagonal_one,diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,diagonal_add]
    refine congrArg diagonal (funext fun i => ?_)
    exact (Real.log_mul (hd i.1).ne' (hd i.2).ne').trans (by rw [mul_one,one_mul])
  change (d.U ⊗ₖ d.U) * diagonal (fun i => Real.log ((tensor d).val i)) *
    (d.U ⊗ₖ d.U)ᵀ = _
  rw [he,← kroneckerMap_transpose,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,d.right]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
