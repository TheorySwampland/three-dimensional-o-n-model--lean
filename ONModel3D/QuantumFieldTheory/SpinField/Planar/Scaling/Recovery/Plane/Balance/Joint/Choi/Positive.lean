module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Choi

/-! A real Choi-positive matrix has a finite reflected expansion. These matrices are
closed under multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I : Type}

private theorem reshuffle_reflected_gram {J : Type*} [Fintype J] (X : J → Matrix I I ℝ) :
    let V : Matrix (D I) J ℝ := Matrix.of fun r j => X j r.1 r.2
    reshuffle (reflected X) = V * Vᵀ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [reshuffle_apply,reflected,Matrix.sum_apply,kronecker_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.of_apply]

theorem reshuffle_reflected_nonneg {J : Type*} [Fintype J] (X : J → Matrix I I ℝ) :
    0 ≤ reshuffle (reflected X) := by
  let V : Matrix (D I) J ℝ := Matrix.of fun r j => X j r.1 r.2
  have hGram : reshuffle (reflected X) = V * Vᵀ := reshuffle_reflected_gram X
  rw [hGram,← conjTranspose_eq_transpose_of_trivial V]
  exact (posSemidef_self_mul_conjTranspose V).nonneg

variable [Fintype I] [DecidableEq I]

theorem reshuffle_nonneg_iff {A : Matrix (D I) (D I) ℝ} :
    0 ≤ reshuffle A ↔ ∃ (J : Type) (_ : Fintype J) (X : J → Matrix I I ℝ), A = reflected X := by
  constructor
  · intro hA
    let S := CFC.sqrt (reshuffle A)
    let X (v : D I) : Matrix I I ℝ := Matrix.of fun i j => S (i,j) v
    have hS : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (CFC.sqrt_nonneg (reshuffle A)).posSemidef.isHermitian.eq
    have hGram : reshuffle (reflected X) = S * Sᵀ := reshuffle_reflected_gram X
    refine ⟨D I,inferInstance,X,reshuffle_involutive.injective ?_⟩
    rw [hGram,hS]
    exact (CFC.sqrt_mul_sqrt_self _ hA).symm
  · rintro ⟨J,_,X,rfl⟩
    exact reshuffle_reflected_nonneg X

theorem reshuffle_mul {A B : Matrix (D I) (D I) ℝ}
    (ha : 0 ≤ reshuffle A) (hb : 0 ≤ reshuffle B) : 0 ≤ reshuffle (A * B) := by
  obtain ⟨J,_,X,rfl⟩ := reshuffle_nonneg_iff.mp ha
  obtain ⟨K,_,Y,rfl⟩ := reshuffle_nonneg_iff.mp hb
  refine reshuffle_nonneg_iff.mpr ⟨J × K,inferInstance,fun p => X p.1 * Y p.2,?_⟩
  simp only [reflected,Matrix.sum_mul,Matrix.mul_sum,Fintype.sum_prod_type,mul_kronecker_mul]
  rw [Finset.sum_comm]

theorem reshuffle_one_nonneg : 0 ≤ reshuffle (1 : Matrix (D I) (D I) ℝ) := by
  refine reshuffle_nonneg_iff.mpr ⟨Unit,inferInstance,fun _ => 1,?_⟩
  simp only [reflected,Fintype.sum_unique,one_kronecker_one]

theorem reshuffle_pow {A : Matrix (D I) (D I) ℝ} (ha : 0 ≤ reshuffle A) (m : ℕ) :
    0 ≤ reshuffle (A ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact reshuffle_one_nonneg
  | succ m ih => rw [pow_succ]; exact reshuffle_mul ih ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
