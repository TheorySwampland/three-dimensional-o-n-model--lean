module

public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Hermitian

/-! The symmetric square root and squared covariance in
longitudinal-zero/sparse.md, lines 46–60. All estimates also hold when
the covariance has zero eigenvalues. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped InnerProductSpace

variable {I : Type*} [Fintype I]
    {K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {L : ℝ}

theorem exists_symmetric_root (h : K.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ) :
    ∃ A : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I, A.IsSymmetric ∧ A.comp A = K := by
  let b := h.eigenvectorBasis rfl
  let d := fun i => Real.sqrt (h.eigenvalues rfl i)
  have hn (i) : 0 ≤ h.eigenvalues rfl i := by
    have he : K (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis rfl i
    simpa only [he, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one] using hp (b i)
  refine ⟨(Matrix.diagonal d).toLin b.toBasis b.toBasis,
    (Matrix.isSymmetric_toLin_iff b).mpr (Matrix.isHermitian_diagonal d), ?_⟩
  apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
  refine Eq.trans ?_ (h.toMatrix_eigenvectorBasis rfl).symm
  rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_toLin,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => Real.mul_self_sqrt (hn i))

theorem square_positive (h : K.IsSymmetric) (x : EuclideanSpace ℝ I) :
    0 ≤ ⟪x, (K.comp K) x⟫_ℝ := by
  rw [LinearMap.comp_apply, ← h x (K x), real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem square_symmetric (h : K.IsSymmetric) : (K.comp K).IsSymmetric := by
  intro x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, h]

theorem square_bound (h : K.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (hu : ∀ x, ⟪x, K x⟫_ℝ ≤ L * ‖x‖^2) (x : EuclideanSpace ℝ I) :
    ⟪x, (K.comp K) x⟫_ℝ ≤ L^2 * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((hp x).trans (hu x))
    (pow_pos (norm_pos_iff.mpr hx) 2)
  obtain ⟨A, hA, rfl⟩ := exists_symmetric_root h hp
  calc
    _ = ⟪A x, (A.comp A) (A x)⟫_ℝ := (hA x (A (A (A x)))).symm
    _ ≤ L * ‖A x‖^2 := hu (A x)
    _ = L * ⟪x, (A.comp A) x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hA, LinearMap.comp_apply]
    _ ≤ L * (L * ‖x‖^2) := mul_le_mul_of_nonneg_left (hu x) hL
    _ = _ := by rw [sq L, mul_assoc]

open scoped Classical in
theorem trace_square (h : K.IsSymmetric) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K) =
      ∑ i, ∑ j, (K (EuclideanSpace.single i 1) j)^2 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, LinearMap.comp_apply, ← h, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
