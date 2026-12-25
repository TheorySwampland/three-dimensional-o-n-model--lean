module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Prefix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Star.Real

/-! One matrix dominates a family of prefix products between different spaces, written
as the off-diagonal blocks of a symmetric matrix on the direct sum. The form of
positive/dominance.md (5) used with the costs of positive/creation.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {R k m n : Type} [Fintype R] [Fintype k] [Fintype m] [Fintype n] [DecidableEq k]
  [DecidableEq n] {c q : ℝ}

theorem top_le_of_dot {A : Matrix m n ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c^2 * (x ⬝ᵥ x)) : top A ≤ c := by
  rw [top_le_iff hc, below_iff (posSemidef_transpose_mul _).isHermitian
    (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  intro x
  rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact h x

theorem top_mul_le [DecidableEq m] (A : Matrix R m ℝ) (B : Matrix m n ℝ) :
    top (A * B) ≤ top A * top B := by
  refine top_le_of_dot (mul_nonneg (top_nonneg A) (top_nonneg B)) fun x => ?_
  rw [← mulVec_mulVec, mul_pow, mul_assoc]
  exact (mulVec_dot_le A _).trans (mul_le_mul_of_nonneg_left (mulVec_dot_le B x) (sq_nonneg _))

theorem top_left_le : top (fromCols (1 : Matrix k k ℝ) (0 : Matrix k n ℝ)) ≤ 1 := by
  refine top_le_of_dot zero_le_one fun x => ?_
  rw [fromCols_mulVec, one_mulVec, zero_mulVec, add_zero, one_pow, one_mul]
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem top_right_le : top (fromCols (0 : Matrix n k ℝ) (1 : Matrix n n ℝ)) ≤ 1 := by
  refine top_le_of_dot zero_le_one fun x => ?_
  rw [fromCols_mulVec, one_mulVec, zero_mulVec, zero_add, one_pow, one_mul]
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_self_nonneg _)

/-- One matrix on the direct sum dominates all prefix products and their negatives. -/
theorem rectangle_bound (hq : 1 < q) : ∃ K, 0 ≤ K ∧ ∀ {R k n : Type} [Fintype R] [Fintype k]
    [Fintype n] [DecidableEq k] [DecidableEq n] (t : R → ℕ) (X : Matrix R k ℝ)
    (V : Matrix R n ℝ), ∃ B : Matrix (k ⊕ n) (k ⊕ n) ℝ, B.PosSemidef ∧
      norm q B ≤ K * (top X * norm q V) ∧ ∀ s,
        Below (fromBlocks 0 (Xᵀ * early t s V) (Xᵀ * early t s V)ᵀ 0) B ∧
        Below (-fromBlocks 0 (Xᵀ * early t s V) (Xᵀ * early t s V)ᵀ 0) B := by
  classical
  obtain ⟨K,hK,h⟩ := prefix_bound hq
  refine ⟨K,hK,fun {R k n} _ _ _ _ _ t X V => ?_⟩
  let I : Matrix k (k ⊕ n) ℝ := fromCols 1 0
  let J : Matrix n (k ⊕ n) ℝ := fromCols 0 1
  obtain ⟨B,hB,h1,h2⟩ := h t (X * I) (V * J)
  have h3 (s : ℕ) : (X * I)ᵀ * early t s (V * J) + ((X * I)ᵀ * early t s (V * J))ᵀ =
      fromBlocks 0 (Xᵀ * early t s V) (Xᵀ * early t s V)ᵀ 0 := by
    have h4 : (X * I)ᵀ * early t s (V * J) =
        fromBlocks 0 (Xᵀ * early t s V) (0 : Matrix n k ℝ) 0 := by
      have h5 : (X * I)ᵀ * early t s (V * J) = Iᵀ * (Xᵀ * early t s V) * J := by
        rw [early_eq, early_eq, transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [h5, transpose_fromCols, transpose_one, transpose_zero, fromRows_mul, Matrix.one_mul,
        Matrix.zero_mul, fromRows_mul_fromCols, Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul,
        Matrix.zero_mul]
    rw [h4, fromBlocks_transpose, fromBlocks_add]
    simp only [transpose_zero, add_zero, zero_add]
  refine ⟨B,hB,h1.trans (mul_le_mul_of_nonneg_left ?_ hK),fun s => ?_⟩
  · refine mul_le_mul ?_ ?_ (norm_nonneg q _) (top_nonneg X)
    · exact (top_mul_le X I).trans (mul_le_of_le_one_right (top_nonneg X) top_left_le)
    · exact (norm_mul_top_le hq V J).trans (mul_le_of_le_one_right (norm_nonneg q V) top_right_le)
  · rw [← h3 s]; exact h2 s

/-- One matrix dominates every family with a finite cost. -/
theorem cost_bound : ∃ K, 0 ≤ K ∧ ∀ {k n : Type} [Fintype k] [Fintype n] [DecidableEq k]
    [DecidableEq n] {Z : ℕ → Matrix k n ℝ} {c : ℝ}, Cost Z c →
    ∃ B : Matrix (k ⊕ n) (k ⊕ n) ℝ, B.PosSemidef ∧ norm 4 B ≤ K * c ∧ ∀ s,
      Below (fromBlocks 0 (Z s) (Z s)ᵀ 0) B ∧ Below (-fromBlocks 0 (Z s) (Z s)ᵀ 0) B := by
  obtain ⟨K,hK,h⟩ := rectangle_bound (q := 4) (by norm_num)
  refine ⟨K,hK,fun {k n} _ _ _ _ {Z c} ⟨R,_,t,X,V,h1,h2⟩ => ?_⟩
  obtain ⟨B,hB,h3,h4⟩ := h t X V
  refine ⟨B,hB,h3.trans (mul_le_mul_of_nonneg_left h2 hK),fun s => ?_⟩
  rw [h1 s]; exact h4 s

/-- One matrix dominates the symmetric parts of a square family with a finite cost. -/
theorem cost_bound_square : ∃ K, 0 ≤ K ∧ ∀ {n : Type} [Fintype n] [DecidableEq n]
    {Z : ℕ → Matrix n n ℝ} {c : ℝ}, Cost Z c → ∃ B : Matrix n n ℝ, B.PosSemidef ∧
      norm 4 B ≤ K * c ∧ ∀ s, Below (Z s + (Z s)ᵀ) B ∧ Below (-(Z s + (Z s)ᵀ)) B := by
  obtain ⟨K,hK,h⟩ := prefix_bound (q := 4) (by norm_num)
  refine ⟨K,hK,fun {n} _ _ {Z c} ⟨R,_,t,X,V,h1,h2⟩ => ?_⟩
  obtain ⟨B,hB,h3,h4⟩ := h t X V
  refine ⟨B,hB,h3.trans (mul_le_mul_of_nonneg_left h2 hK),fun s => ?_⟩
  rw [h1 s]; exact h4 s

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
