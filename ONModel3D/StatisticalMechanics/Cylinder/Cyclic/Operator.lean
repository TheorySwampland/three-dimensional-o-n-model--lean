module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Definition
import Mathlib.Tactic

/-! The largest singular value using the Euclidean operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

omit [DecidableEq I] in
theorem euclidean_sq (x : EuclideanSpace ℝ I) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem dot_le (A : Matrix I I ℝ) (x : I → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec ((EuclideanSpace.equiv I ℝ).symm x)) 2
  rw [mul_pow, euclidean_sq, euclidean_sq] at h
  exact h

theorem norm_le_of_dot {A : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : I → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow, euclidean_sq, euclidean_sq]
  exact h x.ofLp

theorem top_eq (A : Matrix I I ℝ) : Schatten.top A = ‖A‖ := by
  refine le_antisymm ?_ (norm_le_of_dot (Schatten.top_nonneg A) (Schatten.mulVec_dot_le A))
  rw [Schatten.top_le_iff (norm_nonneg _), Schatten.below_iff
    (Schatten.posSemidef_transpose_mul A).isHermitian
    (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  intro x
  rw [Schatten.dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact dot_le A x

theorem pow_bound (A : Matrix I I ℝ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem eigenvalue_le (hD : D.PosSemidef) (i : I) :
    hD.isHermitian.eigenvalues i ≤ ‖D‖ := by
  have h := dot_le D (Schatten.eigenvector hD.isHermitian i)
  rw [Schatten.mulVec_eigenvector, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Schatten.eigenvector_dot, ite_eq_left rfl, mul_one, mul_one, ← sq] at h
  exact (sq_le_sq₀ (hD.eigenvalues_nonneg i) (norm_nonneg _)).mp h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
