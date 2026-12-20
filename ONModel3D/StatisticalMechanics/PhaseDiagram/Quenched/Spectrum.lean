module

public import Mathlib.Analysis.InnerProductSpace.Trace

/-! The real spectral decomposition for the Gaussian square bound in
continuity/quenched.md, lines 65–75. Reindexing the orthonormal
eigenbasis keeps the same index type as the product Gaussian law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open scoped InnerProductSpace

variable {I : Type*} [Fintype I]

theorem exists_spectrum {B : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {L : ℝ}
    (h : B.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ)
    (hu : ∀ x, ⟪x, B x⟫_ℝ ≤ L * ‖x‖ ^ 2) :
    ∃ (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (b : I → ℝ),
      (∀ i, b i ∈ Set.Icc 0 L) ∧ (∑ i, b i) = LinearMap.trace ℝ (EuclideanSpace ℝ I) B ∧
      ∀ x, ⟪x, B x⟫_ℝ = ∑ i, b i * (U x i) ^ 2 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I := finrank_euclideanSpace
  let e := Fintype.equivFin I
  let V := (h.eigenvectorBasis hn).reindex e.symm
  let b (i : I) := h.eigenvalues hn (e i)
  have he (i : I) : B (V i) = b i • V i := by
    rw [show V i = h.eigenvectorBasis hn (e i) from
      OrthonormalBasis.reindex_apply _ _ _]
    exact h.apply_eigenvectorBasis hn (e i)
  refine ⟨V.repr, b, ?_, ?_, ?_⟩
  · intro i
    simpa only [Set.mem_Icc, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
      V.norm_eq_one, one_pow, mul_one] using And.intro (hp (V i)) (hu (V i))
  · rw [h.trace_eq_sum_eigenvalues hn]
    exact e.sum_comp (h.eigenvalues hn)
  · intro x
    rw [← V.sum_inner_mul_inner x (B x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h (V i) x, he, real_inner_smul_left, real_inner_comm (V i) x, V.repr_apply_apply,
      mul_left_comm, sq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
