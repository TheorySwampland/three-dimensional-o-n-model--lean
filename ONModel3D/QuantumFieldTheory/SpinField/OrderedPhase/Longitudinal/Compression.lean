module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Root

/-! Contraction of the Hilbert–Schmidt norm under compression in
longitudinal-zero/sparse.md, lines 48–60. Cyclicity of the trace lets
both applications of the contraction act on the left. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped InnerProductSpace

variable {I : Type*} [Fintype I]
    {K T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

theorem compression_symmetric (hK : K.IsSymmetric) (hT : T.IsSymmetric) :
    (T.comp (K.comp T)).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [hT, hK, hT]

theorem compression_positive (hT : T.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (x : EuclideanSpace ℝ I) : 0 ≤ ⟪x, T.comp (K.comp T) x⟫_ℝ := by
  rw [LinearMap.comp_apply, ← hT, LinearMap.comp_apply]
  exact hp (T x)

private theorem trace_pair (A B : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (h : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, B y⟫_ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I) (B.comp A) =
      ∑ i, ‖A (EuclideanSpace.basisFun I ℝ i)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.comp_apply, ← h, real_inner_self_eq_norm_sq]

theorem trace_compression_square_le (hK : K.IsSymmetric) (hT : T.IsSymmetric)
    (hnorm : ∀ x, ‖T x‖ ≤ ‖x‖) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I)
        ((T.comp (K.comp T)).comp (T.comp (K.comp T))) ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K) := by
  have h₁ (x y) : ⟪K.comp T x, y⟫_ℝ = ⟪x, T.comp K y⟫_ℝ := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hK, hT]
  have h₂ (x y) : ⟪T.comp K x, y⟫_ℝ = ⟪x, K.comp T y⟫_ℝ := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, hK]
  have hc (x) := pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2
  calc
    _ ≤ LinearMap.trace ℝ (EuclideanSpace ℝ I) ((T.comp K).comp (K.comp T)) := by
      rw [trace_pair _ _ (compression_symmetric hK hT), trace_pair _ _ h₁]
      exact Finset.sum_le_sum fun _ _ => hc _
    _ = LinearMap.trace ℝ (EuclideanSpace ℝ I) ((K.comp T).comp (T.comp K)) :=
      LinearMap.trace_comp_comm' _ _
    _ ≤ _ := by
      rw [trace_pair _ _ h₂, trace_pair _ _ hK]
      exact Finset.sum_le_sum fun _ _ => hc _

theorem norm_le_sqrt_trace_square (hK : K.IsSymmetric) (x : EuclideanSpace ℝ I) :
    ‖K x‖ ≤ Real.sqrt (LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K)) * ‖x‖ := by
  have hs : ‖K x‖^2 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K) * ‖x‖^2 := by
    let b := EuclideanSpace.basisFun I ℝ
    rw [← b.sum_sq_inner_right (K x), trace_pair _ _ hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hK, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem inner_le_sqrt_trace_square (hK : K.IsSymmetric) (x : EuclideanSpace ℝ I) :
    ⟪x, K x⟫_ℝ ≤ Real.sqrt (LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K)) * ‖x‖^2 := by
  rw [real_inner_comm]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_le_sqrt_trace_square hK x) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
