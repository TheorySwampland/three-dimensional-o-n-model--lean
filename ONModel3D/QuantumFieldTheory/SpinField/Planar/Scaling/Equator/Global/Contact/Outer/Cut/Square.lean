module

public import UniqueCFT.Entropy.Kosaki.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Weighted norms and the loss on the discarded rows of a real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut

open Matrix
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℝ} {t K E : ℝ}

theorem positive {A : Matrix ι ι ℝ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (ρ*A).trace := by
  let D := SSA.Resolution.spectral hρ
  rw [D.trace_mul]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (D.nonneg i) ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hA.conjTranspose_mul_mul_same D.U).diag_nonneg (i := i)

omit [DecidableEq ι] in
theorem square (hρ : ρ.PosSemidef) (X : Matrix ι ι ℝ) :
    0 ≤ (ρ*(Xᵀ*X)).trace := by
  have hu := (hρ.mul_mul_conjTranspose_same X).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc] at hu

omit [DecidableEq ι] in
theorem crossed (hρ : ρ.PosSemidef) (ht : 0 < t) (P X : Matrix ι ι ℝ)
    (hp : Pᵀ = P) (hi : P*P = P) :
    2*(ρ*(P*X)).trace - t*(ρ*((P*X)ᵀ*(P*X))).trace ≤ (ρ*P).trace / t := by
  have hy : (ρ*(P*X)ᵀ).trace = (ρ*(P*X)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose,
      show ρᵀ = ρ by simpa only [conjTranspose_eq_transpose_of_trivial] using hρ.isHermitian.eq,
      trace_mul_comm]
  have hd : (P*X)ᵀ*P = (P*X)ᵀ := by
    rw [transpose_mul, hp, Matrix.mul_assoc, hi]
  have hz : P*(P*X) = P*X := by rw [← Matrix.mul_assoc, hi]
  have h := square hρ (P - t • (P*X))
  simp only [transpose_sub,transpose_smul,hp,Matrix.sub_mul,Matrix.mul_sub,hi,Matrix.mul_smul,
    hz,Matrix.smul_mul,hd,trace_sub,trace_smul,hy] at h
  rw [le_div_iff₀ ht]
  simp only [smul_eq_mul] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut
end
