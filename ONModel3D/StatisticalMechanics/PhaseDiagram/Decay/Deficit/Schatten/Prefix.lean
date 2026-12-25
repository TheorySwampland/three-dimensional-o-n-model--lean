module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Past
import Mathlib.Algebra.Order.Star.Real

/-! One matrix dominates all prefix products of two factors in different norms,
positive/dominance.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {ι k m n : Type} [Fintype ι] [Fintype k] [Fintype m] [Fintype n] {q c : ℝ}

theorem dot_decomposition (c : ι → ℝ) (a : ι → m → ℝ) (b : ι → n → ℝ) (x : m → ℝ) (y : n → ℝ) :
    x ⬝ᵥ (∑ i, c i • vecMulVec (a i) (b i)) *ᵥ y = ∑ i, c i * ((a i ⬝ᵥ x) * (b i ⬝ᵥ y)) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

theorem posSemidef_decomposition {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (a : ι → n → ℝ) :
    (∑ i, c i • vecMulVec (a i) (a i)).PosSemidef := by
  refine posSemidef_iff.mpr ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, transpose_vecMulVec]
  · rw [dot_decomposition]
    exact sum_nonneg fun i _ => mul_nonneg (hc i) (mul_self_nonneg _)

omit [Fintype n] in
theorem isHermitian_add_transpose_self' (A : Matrix n n ℝ) : (A + Aᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
    add_comm]

theorem dot_add_transpose (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (A + Aᵀ) *ᵥ x = 2 * (x ⬝ᵥ A *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm x (x ᵥ* A),
    ← dotProduct_mulVec, two_mul]

/-- One matrix dominates all prefix products and their negatives. -/
theorem prefix_bound (hq : 1 < q) : ∃ K, 0 ≤ K ∧ ∀ {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] (t : m → ℕ) (X Z : Matrix m n ℝ), ∃ B : Matrix n n ℝ, B.PosSemidef ∧
      norm q B ≤ K * (top X * norm q Z) ∧ ∀ s,
        Below (Xᵀ * early t s Z + (Xᵀ * early t s Z)ᵀ) B ∧
        Below (-(Xᵀ * early t s Z + (Xᵀ * early t s Z)ᵀ)) B := by
  classical
  obtain ⟨K,hK,h⟩ := exists_past hq
  refine ⟨1 + K, by linarith, fun {m n} _ _ _ t X Z => ?_⟩
  set ξ := top X with hξ
  rcases (top_nonneg X).eq_or_lt with h0 | h0
  · refine ⟨0, PosSemidef.zero, ?_, fun s => ?_⟩
    · rw [norm_zero hq, hξ, ← h0, zero_mul, mul_zero]
    · rw [eq_zero_of_top h0.symm, transpose_zero, Matrix.zero_mul, transpose_zero, add_zero,
        _root_.neg_zero]
      exact ⟨Below.refl 0, Below.refl 0⟩
  obtain ⟨u,v,hu,hv,hZ,-⟩ := exists_svd Z
  have hs := singular_nonneg Z
  let A : Matrix n n ℝ := ∑ i, singular Z i • vecMulVec (v i) (v i)
  let U : Matrix m m ℝ := ∑ i, singular Z i • vecMulVec (u i) (u i)
  have hA : A.PosSemidef := posSemidef_decomposition hs v
  have hU : U.PosSemidef := posSemidef_decomposition hs u
  have hle {k : Type} [Fintype k] [DecidableEq k] {w : n → k → ℝ} (hw : Bessel w) :
      norm q (∑ i, singular Z i • vecMulVec (w i) (w i)) ≤ norm q Z := by
    have hq0 : 0 < q := by linarith
    refine (Real.rpow_le_rpow_iff (norm_nonneg q _) (norm_nonneg q Z) hq0).mp ?_
    rw [norm_rpow hq0 Z]
    exact norm_rpow_le hq.le hw hw hs rfl
  obtain ⟨D,hD,hD1,hD2⟩ := h t hU
  have hD' : (Xᵀ * D * X).PosSemidef := by
    have h1 := (below_zero hD).conj X
    rwa [Matrix.mul_zero, Matrix.zero_mul, Below, sub_zero] at h1
  have hξ' : 0 < ξ := h0
  refine ⟨ξ • A + ξ⁻¹ • (Xᵀ * D * X), (smul_posSemidef hA hξ'.le).add
    (smul_posSemidef hD' (inv_nonneg.mpr hξ'.le)), ?_, fun s => ?_⟩
  · refine (norm_add_le hq _ _).trans ?_
    rw [norm_smul hq, norm_smul hq, abs_of_pos hξ', abs_of_pos (inv_pos.mpr hξ')]
    have h1 : norm q (Xᵀ * D * X) ≤ ξ * (K * norm q Z) * ξ := by
      refine (norm_mul_top_le hq _ _).trans (mul_le_mul_of_nonneg_right ?_ hξ'.le)
      refine (norm_mul_le_top hq _ _).trans ?_
      rw [top_transpose]
      exact mul_le_mul_of_nonneg_left (hD1.trans (mul_le_mul_of_nonneg_left (hle hu) hK.le))
        hξ'.le
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hξ'.le)
    have h3 : ξ⁻¹ * (ξ * (K * norm q Z) * ξ) = K * (ξ * norm q Z) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left (hle hv) hξ'.le
    rw [h3] at h2
    change ξ * norm q A ≤ _ at h4
    linarith
  · have hB : (ξ • A + ξ⁻¹ • (Xᵀ * D * X)).IsHermitian := ((smul_posSemidef hA hξ'.le).add
      (smul_posSemidef hD' (inv_nonneg.mpr hξ'.le))).isHermitian
    have key (x : n → ℝ) : |x ⬝ᵥ (Xᵀ * early t s Z + (Xᵀ * early t s Z)ᵀ) *ᵥ x| ≤
        x ⬝ᵥ (ξ • A + ξ⁻¹ • (Xᵀ * D * X)) *ᵥ x := by
      let w : m → ℝ := past t s *ᵥ (X *ᵥ x)
      have h1 : x ⬝ᵥ (Xᵀ * early t s Z) *ᵥ x = w ⬝ᵥ Z *ᵥ x := by
        rw [early_eq, ← Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec x,
          ← mulVec_transpose, transpose_mul, transpose_transpose, past_transpose, ← mulVec_mulVec]
      have h2 : w ⬝ᵥ U *ᵥ w ≤ x ⬝ᵥ (Xᵀ * D * X) *ᵥ x := by
        have h3 := (hD2 s).le (X *ᵥ x)
        have h4 : (X *ᵥ x) ⬝ᵥ (past t s * U * past t s) *ᵥ (X *ᵥ x) = w ⬝ᵥ U *ᵥ w := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
            past_transpose, ← mulVec_mulVec]
        have h5 : (X *ᵥ x) ⬝ᵥ D *ᵥ (X *ᵥ x) = x ⬝ᵥ (Xᵀ * D * X) *ᵥ x := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose,
            ← mulVec_mulVec]
        rwa [h4, h5] at h3
      rw [dot_add_transpose, h1]
      conv_lhs => rw [hZ, dot_decomposition]
      have h3 : x ⬝ᵥ A *ᵥ x = ∑ i, singular Z i * ((v i ⬝ᵥ x) * (v i ⬝ᵥ x)) :=
        dot_decomposition _ _ _ _ _
      have h4 : w ⬝ᵥ U *ᵥ w = ∑ i, singular Z i * ((u i ⬝ᵥ w) * (u i ⬝ᵥ w)) :=
        dot_decomposition _ _ _ _ _
      rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2
        (inv_nonneg.mpr hξ'.le)))
      rw [h3, h4, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      have h5 : ξ * ((v i ⬝ᵥ x) * (v i ⬝ᵥ x)) + ξ⁻¹ * ((u i ⬝ᵥ w) * (u i ⬝ᵥ w)) -
          2 * |(u i ⬝ᵥ w) * (v i ⬝ᵥ x)| = ξ⁻¹ * (ξ * |v i ⬝ᵥ x| - |u i ⬝ᵥ w|)^2 := by
        rw [abs_mul, ← abs_mul_abs_self (v i ⬝ᵥ x), ← abs_mul_abs_self (u i ⬝ᵥ w)]
        field_simp
        ring
      have h6 : 0 ≤ ξ⁻¹ * (ξ * |v i ⬝ᵥ x| - |u i ⬝ᵥ w|)^2 :=
        mul_nonneg (inv_nonneg.mpr hξ'.le) (sq_nonneg _)
      rw [abs_mul, abs_two, abs_mul, abs_of_nonneg (hs i)]
      nlinarith [mul_nonneg (hs i) (h5 ▸ h6)]
    have hS := isHermitian_add_transpose_self' (Xᵀ * early t s Z)
    exact ⟨(below_iff hS hB).mpr fun x => (le_abs_self _).trans (key x),
      (below_iff hS.neg hB).mpr fun x => by
        rw [neg_mulVec, dotProduct_neg]; exact (neg_le_abs _).trans (key x)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
