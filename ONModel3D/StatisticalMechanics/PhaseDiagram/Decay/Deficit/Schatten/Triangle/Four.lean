module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Mask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The square and fourth order bounds of a nested truncation, slow/triangle.md (1).
The proof is given over the reals and the complex numbers at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k] {𝕜 : Type} [RCLike 𝕜]

/-- The sum of the squared entries. -/
def frob (M : Matrix m n 𝕜) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

open scoped Classical in
/-- The entries at the positions `r`, over either field. -/
def crop (r : m → n → Prop) (M : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun x i => if r x i then M x i else 0

omit [Fintype m] [Fintype n] in
theorem crop_real (r : m → n → Prop) (M : Matrix m n ℝ) : crop r M = mask r M := rfl

theorem frob_nonneg (M : Matrix m n 𝕜) : 0 ≤ frob M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_conjTranspose (M : Matrix m n 𝕜) : frob Mᴴ = frob M := by
  simp only [frob, conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem ofReal_frob (M : Matrix m n 𝕜) : ((frob M : ℝ) : 𝕜) = trace (Mᴴ * M) := by
  simp only [frob, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, RCLike.conj_mul]
  push_cast
  rfl

theorem frob_mul_conjTranspose (M : Matrix m n 𝕜) : frob (M * Mᴴ) = frob (Mᴴ * M) := by
  have h : ((frob (M * Mᴴ) : ℝ) : 𝕜) = ((frob (Mᴴ * M) : ℝ) : 𝕜) := by
    rw [ofReal_frob, ofReal_frob]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact_mod_cast h

/-- Cauchy's inequality for the pairing of two matrices. -/
theorem norm_sum_mul_sq_le (A : Matrix m n 𝕜) (B : Matrix m n 𝕜) :
    ‖∑ i, ∑ j, A i j * B i j‖ ^ 2 ≤ frob A * frob B := by
  have h : ‖∑ i, ∑ j, A i j * B i j‖ ≤ ∑ q : m × n, ‖A q.1 q.2‖ * ‖B q.1 q.2‖ := by
    rw [← Fintype.sum_prod_type' fun i j => A i j * B i j]
    exact (_root_.norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  calc _ ≤ (∑ q : m × n, ‖A q.1 q.2‖ * ‖B q.1 q.2‖) ^ 2 := by gcongr
    _ ≤ (∑ q : m × n, ‖A q.1 q.2‖ ^ 2) * ∑ q : m × n, ‖B q.1 q.2‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [Fintype.sum_prod_type' fun i j => ‖A i j‖ ^ 2,
        Fintype.sum_prod_type' fun i j => ‖B i j‖ ^ 2]
      rfl

/-- The square norm of a product is at most the product of the fourth order norms. -/
theorem frob_mul_sq_le (M : Matrix m n 𝕜) (N : Matrix m k 𝕜) :
    frob (Mᴴ * N) ^ 2 ≤ frob (Mᴴ * M) * frob (Nᴴ * N) := by
  have h : ((frob (Mᴴ * N) : ℝ) : 𝕜) = ∑ i, ∑ j, (M * Mᴴ) i j * (N * Nᴴ)ᵀ i j := by
    rw [ofReal_frob]
    calc trace ((Mᴴ * N)ᴴ * (Mᴴ * N)) = trace (M * Mᴴ * (N * Nᴴ)) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [trace, diag_apply, Matrix.mul_apply (M := M * Mᴴ), transpose_apply]
  have e : frob (N * Nᴴ)ᵀ = frob (N * Nᴴ) := by
    simp only [frob, transpose_apply]
    exact Finset.sum_comm
  have g := norm_sum_mul_sq_le (M * Mᴴ) (N * Nᴴ)ᵀ
  rwa [← h, RCLike.norm_ofReal, sq_abs, e, frob_mul_conjTranspose, frob_mul_conjTranspose] at g

theorem frob_crop_le (r : m → n → Prop) (M : Matrix m n 𝕜) : frob (crop r M) ≤ frob M := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : r i j <;> simp [crop, h]

omit [Fintype m] [Fintype n] in
/-- The positions of two columns are ordered by inclusion. -/
theorem Nested.total {r : m → n → Prop} (h : Nested r) (i j : n) :
    (∀ x, r x i → r x j) ∨ ∀ x, r x j → r x i := by
  by_contra! hc
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
  exact (h x y i j hx hy).elim hx' hy'

omit [Fintype n] in
theorem crop_mul_left {r : m → n → Prop} (M : Matrix m n 𝕜) {i j : n}
    (h : ∀ x, r x i → r x j) :
    ((crop r M)ᴴ * crop r M) i j = ((crop r M)ᴴ * M) i j := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : r x i
  · simp [crop, hx, h x hx]
  · simp [crop, hx]

omit [Fintype n] in
theorem crop_mul_right {r : m → n → Prop} (M : Matrix m n 𝕜) {i j : n}
    (h : ∀ x, r x j → r x i) :
    ((crop r M)ᴴ * crop r M) i j = (Mᴴ * crop r M) i j := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : r x j
  · simp [crop, hx, h x hx]
  · simp [crop, hx]

/-- The fourth order bound of a nested truncation. -/
theorem frob_crop_mul_le {r : m → n → Prop} (hr : Nested r) (M : Matrix m n 𝕜) :
    frob ((crop r M)ᴴ * crop r M) ≤ 4 * frob (Mᴴ * M) := by
  set N := crop r M with hN
  have h1 : frob (Nᴴ * N) ≤ 2 * frob (Mᴴ * N) := by
    have e : frob (Nᴴ * M) = frob (Mᴴ * N) := by
      rw [← frob_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    calc frob (Nᴴ * N) ≤ frob (Nᴴ * M) + frob (Mᴴ * N) := by
          simp only [frob, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rcases hr.total i j with h | h
          · rw [hN, crop_mul_left M h]
            exact le_add_of_nonneg_right (sq_nonneg _)
          · rw [hN, crop_mul_right M h]
            exact le_add_of_nonneg_left (sq_nonneg _)
      _ = _ := by rw [e]; ring
  have h2 := frob_mul_sq_le M N
  have h3 := frob_nonneg (Nᴴ * N)
  have h4 := frob_nonneg (Mᴴ * M)
  rcases h3.eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    nlinarith [mul_self_le_mul_self h3 h1]

section Real

variable [DecidableEq n]

theorem frob_eq_norm (M : Matrix m n ℝ) : frob M = norm 2 M ^ 2 := by
  rw [norm_two_sq, frob]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Real.norm_eq_abs, sq_abs]

theorem frob_mul_eq_norm (M : Matrix m n ℝ) : frob (Mᴴ * M) = norm 4 M ^ 4 := by
  rw [norm_four_pow, frob]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Real.norm_eq_abs, sq_abs]; rfl

/-- A truncation contracts the square norm. -/
theorem norm_two_mask_le (r : m → n → Prop) (M : Matrix m n ℝ) :
    norm 2 (mask r M) ≤ norm 2 M := by
  have h := frob_crop_le r M
  rw [crop_real, frob_eq_norm, frob_eq_norm] at h
  exact (sq_le_sq₀ (norm_nonneg _ _) (norm_nonneg _ _)).mp h

/-- The fourth order norm of a nested truncation. -/
theorem norm_four_mask_le {r : m → n → Prop} (hr : Nested r) (M : Matrix m n ℝ) :
    norm 4 (mask r M) ≤ √2 * norm 4 M := by
  have h := frob_crop_mul_le hr M
  rw [crop_real, frob_mul_eq_norm, frob_mul_eq_norm] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _ _)) four_ne_zero).mp (h.trans_eq ?_)
  rw [mul_pow, show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

end Real

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
