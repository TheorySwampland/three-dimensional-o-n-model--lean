module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Order
import Mathlib.Tactic

/-! Effect of the endpoint coordinate change on the Hessian. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem hsSq_add_le (M N : Matrix ι κ ℝ) : hsSq (M + N) ≤ 2 * hsSq M + 2 * hsSq N := by
  simp only [hsSq, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    linarith [sq_nonneg (M i j - N i j)]

theorem hsSq_neg (M : Matrix ι κ ℝ) : hsSq (-M) = hsSq M := by simp [hsSq]

variable [DecidableEq ι] {φ r V : ι → ℝ} {H : Matrix ι ι ℝ} {K C : ℝ}

/-- A diagonal change in input and output plus the diagonal derivative of the cutoff. -/
def cut (φ r : ι → ℝ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal φ * H * diagonal φ + diagonal r

theorem cut_isSymm (φ r : ι → ℝ) (h : H.IsSymm) : (cut φ r H).IsSymm := by
  unfold IsSymm cut
  rw [transpose_add, transpose_mul, transpose_mul, h.eq, diagonal_transpose,
    diagonal_transpose, Matrix.mul_assoc]

theorem cut_mulVec (φ r : ι → ℝ) (H : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (cut φ r H *ᵥ x) i = φ i * (H *ᵥ (diagonal φ *ᵥ x)) i + r i * x i := by
  rw [cut, Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.add_apply,
    mulVec_diagonal, mulVec_diagonal]

theorem diagonal_contract (hφ : ∀ i, |φ i| ≤ 1) (x : ι → ℝ) :
    (diagonal φ *ᵥ x) ⬝ᵥ (diagonal φ *ᵥ x) ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec_diagonal, ← sq, mul_pow]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using sq_le_sq.mpr ((hφ i).trans (le_abs_self (1 : ℝ)))

theorem hsSq_cut_le (hφ : ∀ i, |φ i| ≤ 1) (r : ι → ℝ) (H : Matrix ι ι ℝ) :
    hsSq (cut φ r H) ≤ 2 * hsSq H + 2 * ∑ i, r i ^ 2 := by
  have h (M : Matrix ι ι ℝ) : hsSq (diagonal φ * M) ≤ hsSq M := by
    simpa using hsSq_mul_le (M := diagonal φ) (C := 1)
      (fun x => by simpa using diagonal_contract hφ x) M
  have hr : hsSq (H * diagonal φ) ≤ hsSq H := by
    rw [← hsSq_transpose, transpose_mul, diagonal_transpose]
    exact (h _).trans_eq (hsSq_transpose H)
  have hd : hsSq (diagonal r) = ∑ i, r i ^ 2 := by
    simp [hsSq, diagonal_apply, ite_pow]
  rw [cut, Matrix.mul_assoc]
  exact (hsSq_add_le _ _).trans (by rw [hd]; gcongr; exact (h _).trans hr)

theorem hsSq_cut_velocity_le (hφ : ∀ i, |φ i| ≤ 1) (hr : ∀ i, |r i| ≤ K)
    (V : ι → ℝ) (H : Matrix ι ι ℝ) :
    hsSq (cut φ (fun i => r i * V i) H) ≤ 2 * hsSq H + 2 * K ^ 2 * (∑ i, V i ^ 2) := by
  refine (hsSq_cut_le hφ _ H).trans ?_
  rw [mul_assoc, Finset.mul_sum _ _ (K ^ 2)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hr i).trans (le_abs_self _))) (sq_nonneg _)

theorem Upper.cut (hH : Upper H C) (hC : 0 ≤ C) (hφ : ∀ i, |φ i| ≤ 1)
    (hr : ∀ i, r i ≤ K) : Upper (Linear.cut φ r H) (C + K) := by
  apply Upper.add _ (upper_diagonal hr)
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    diagonal_transpose]
  exact (hH _).trans (mul_le_mul_of_nonneg_left (diagonal_contract hφ x) hC)

theorem Upper.neg_cut (hH : Upper (-H) C) (hC : 0 ≤ C) (hφ : ∀ i, |φ i| ≤ 1)
    (hr : ∀ i, -r i ≤ K) : Upper (-Linear.cut φ r H) (C + K) := by
  have h := hH.cut hC hφ (r := -r) hr
  simpa only [Linear.cut, Matrix.mul_neg, Matrix.neg_mul, diagonal_neg, neg_add] using! h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
