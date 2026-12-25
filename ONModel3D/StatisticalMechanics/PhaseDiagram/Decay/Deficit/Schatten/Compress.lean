module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Attain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Deduction
import Mathlib.Algebra.Order.Star.Real

/-! Positive matrices compressed by the partial sums of positive matrices, the pointwise
part of slow/cap.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {n : Type} [Fintype n] [DecidableEq n] {p q K : ℝ}

omit [DecidableEq n] in
theorem stack_mul_stack (S : ℕ) (X Y : ℕ → Matrix n n ℝ) :
    (stack S X)ᵀ * stack S Y = ∑ t ∈ range S, (X t)ᵀ * Y t := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply, sum_range, Matrix.mul_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => by rw [Matrix.mul_apply]; rfl

omit [DecidableEq n] in
/-- The product with a partial sum of squares is a truncation. -/
theorem stack_partial (S : ℕ) (R W : ℕ → Matrix n n ℝ) :
    (stack S fun t => R t * ∑ s ∈ range (t+1), (W s)ᵀ * W s) =
      mask (fun (z w : Fin S × n) => (w.1:ℕ) ≤ (z.1:ℕ)) (stack S R * (stack S W)ᵀ) *
        stack S W := by
  classical
  refine Matrix.ext fun z j => ?_
  obtain ⟨t,a⟩ := z
  have h1 (s : Fin S) : ∑ b, mask (fun (z w : Fin S × n) => (w.1:ℕ) ≤ (z.1:ℕ))
      (stack S R * (stack S W)ᵀ) (t,a) (s,b) * stack S W (s,b) j =
      if (s:ℕ) ≤ t then (R t * ((W s)ᵀ * W s)) a j else 0 := by
    split_ifs with h
    · rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [mask_of_pos (r := fun (z w : Fin S × n) => (w.1:ℕ) ≤ (z.1:ℕ)) _ h]
      rfl
    · refine sum_eq_zero fun b _ => ?_
      rw [mask_of_neg (r := fun (z w : Fin S × n) => (w.1:ℕ) ≤ (z.1:ℕ)) _ h, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1]
  rw [← sum_range (fun s => if s ≤ (t:ℕ) then (R t * ((W s)ᵀ * W s)) a j else 0), ← sum_filter]
  have h2 : (range S).filter (fun s => s ≤ (t:ℕ)) = range ((t:ℕ)+1) := by
    ext s
    simp only [mem_filter, mem_range]
    have := t.isLt
    omega
  rw [h2, ← Matrix.sum_apply, ← Matrix.mul_sum]
  rfl

/-- The square of a sum of positive matrices against its compressed increments. -/
theorem norm_cube_le (hq : 3 ≤ q) {E : ℕ → Matrix n n ℝ} (hE : ∀ s, (E s).PosSemidef) (S : ℕ) :
    norm q (∑ s ∈ range S, E s) ^ 3 ≤ 4 * norm (q/3) (∑ t ∈ range S,
      (∑ s ∈ range (t+1), E s) * E t * ∑ s ∈ range (t+1), E s) := by
  let Y : ℕ → Matrix n n ℝ := fun t => ∑ s ∈ range t, E s
  have hY (t : ℕ) : (Y t)ᵀ = Y t := posSemidef_transpose (posSemidef_sum _ fun s _ => hE s)
  choose W hW hW' using fun s => exists_root (hE s)
  have hWt (s : ℕ) : (W s)ᵀ = W s := posSemidef_transpose (hW s)
  let V := stack S W
  let G := stack S fun t => W t * Y (t+1)
  let A := ∑ t ∈ range S, Y (t+1) * E t * Y (t+1)
  let B := ∑ t ∈ range S, Y (t+1) * E t
  have hV : Vᵀ * V = Y S := by
    simp only [V, stack_mul_stack, hWt, hW', Y]
  have hG : Gᵀ * G = A := by
    simp only [G, A, stack_mul_stack, transpose_mul, hWt, hY]
    exact sum_congr rfl fun t _ => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W t), hW', Matrix.mul_assoc]
  have hB : Gᵀ * V = B := by
    simp only [G, V, B, stack_mul_stack, transpose_mul, hWt, hY]
    exact sum_congr rfl fun t _ => by rw [Matrix.mul_assoc, hW']
  have hsq : Below ((Y S)ᵀ * Y S) (B + Bᵀ) := by
    have h1 : B + Bᵀ - (Y S)ᵀ * Y S = ∑ t ∈ range S, (E t)ᵀ * E t := by
      have h2 := sum_range_sub (fun t => Y t * Y t) S
      have h3 : Y 0 = 0 := by simp only [Y, range_zero, sum_empty]
      rw [h3, Matrix.zero_mul, sub_zero] at h2
      rw [hY, ← h2, transpose_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      have h4 : Y (t+1) = Y t + E t := sum_range_succ _ _
      rw [transpose_mul, hY, posSemidef_transpose (hE t), h4]
      noncomm_ring
    rw [Below, h1]
    exact posSemidef_sum _ fun t _ => posSemidef_transpose_mul _
  have hq0 : 0 < q := by linarith
  set N := norm q (Y S)
  have hN : 0 ≤ N := norm_nonneg q _
  have h1 : N ^ 2 ≤ 2 * (norm (2*(q/3)) G * norm (2*q) V) := by
    have h2 := norm_mono (p := q/2) (by linarith) (posSemidef_transpose_mul (Y S)) hsq
    rw [norm_transpose_mul_self (by linarith), mul_div_cancel₀ q two_ne_zero] at h2
    refine h2.trans ((norm_add_le (by linarith) _ _).trans ?_)
    rw [norm_transpose (by linarith), ← two_mul, ← hB]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    have h3 := norm_mul_le (p := 2*(q/3)) (q := 2*q) (r := q/2) (by linarith) (by linarith)
      (by field_simp; norm_num) Gᵀ V
    rwa [norm_transpose (by linarith)] at h3
  have h2 : norm (2*(q/3)) G ^ 2 = norm (q/3) A := by
    rw [← hG, norm_transpose_mul_self (by linarith)]
  have h3 : norm (2*q) V ^ 2 = N := by
    rw [← norm_transpose_mul_self (by linarith), hV]
  have h4 : N ^ 3 * N ≤ 4 * norm (q/3) A * N := by
    have h5 := pow_le_pow_left₀ (sq_nonneg N) h1 2
    have h6 : (2 * (norm (2*(q/3)) G * norm (2*q) V)) ^ 2 =
        4 * norm (2*(q/3)) G ^ 2 * norm (2*q) V ^ 2 := by ring
    rw [h6, h2, h3] at h5
    linarith
  change N ^ 3 ≤ 4 * norm (q/3) A
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0]
    have := norm_nonneg (q/3) A
    norm_num
    exact this
  · exact le_of_mul_le_mul_right h4 h0

/-- Positive matrices compressed by the partial sums. -/
theorem norm_compress_le (hq : 3 ≤ q) (hK : Triangular q K) {E X : ℕ → Matrix n n ℝ}
    (hE : ∀ s, (E s).PosSemidef) (hX : ∀ s, (X s).PosSemidef) (S : ℕ) :
    norm (q/3) (∑ t ∈ range S, (∑ s ∈ range (t+1), E s) * X t * ∑ s ∈ range (t+1), E s) ≤
      K^2 * (norm q (∑ t ∈ range S, X t) * norm q (∑ s ∈ range S, E s) ^ 2) := by
  let Y : ℕ → Matrix n n ℝ := fun t => ∑ s ∈ range t, E s
  have hY (t : ℕ) : (Y t)ᵀ = Y t := posSemidef_transpose (posSemidef_sum _ fun s _ => hE s)
  choose W hW hW' using fun s => exists_root (hE s)
  choose R hR hR' using fun s => exists_root (hX s)
  have hWt (s : ℕ) : (W s)ᵀ = W s := posSemidef_transpose (hW s)
  have hRt (s : ℕ) : (R s)ᵀ = R s := posSemidef_transpose (hR s)
  let V := stack S W
  let U := stack S R
  let G := stack S fun t => R t * Y (t+1)
  have hV : norm (2*q) V ^ 2 = norm q (Y S) := by
    rw [← norm_transpose_mul_self (by linarith)]
    simp only [V, stack_mul_stack, hWt, hW', Y]
  have hU : norm (2*q) U ^ 2 = norm q (∑ t ∈ range S, X t) := by
    rw [← norm_transpose_mul_self (by linarith)]
    simp only [U, stack_mul_stack, hRt, hR']
  have hG : Gᵀ * G = ∑ t ∈ range S, Y (t+1) * X t * Y (t+1) := by
    simp only [G, stack_mul_stack, transpose_mul, hRt, hY]
    exact sum_congr rfl fun t _ => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R t), hR', Matrix.mul_assoc]
  have hG' : G = mask (fun (z w : Fin S × n) => (w.1:ℕ) ≤ (z.1:ℕ)) (U * Vᵀ) * V := by
    rw [← stack_partial]
    simp only [G, hWt, hW', Y]
  have hU0 := norm_nonneg (2*q) U
  have hV0 := norm_nonneg (2*q) V
  have h1 : norm (2*(q/3)) G ≤ K * (norm (2*q) U * norm (2*q) V) * norm (2*q) V := by
    rw [hG']
    refine (norm_mul_le (p := q) (q := 2*q) (by linarith) (by linarith)
      (by field_simp; norm_num) _ _).trans (mul_le_mul_of_nonneg_right ?_ hV0)
    refine (hK.2 (nested_le _ _) _).trans (mul_le_mul_of_nonneg_left ?_ hK.1)
    have h2 := norm_mul_le (p := 2*q) (q := 2*q) (r := q) (by linarith) (by linarith)
      (by field_simp; norm_num) U Vᵀ
    rwa [norm_transpose (by linarith)] at h2
  change norm (q/3) (∑ t ∈ range S, Y (t+1) * X t * Y (t+1)) ≤ _ * (_ * norm q (Y S) ^ 2)
  rw [← hG, norm_transpose_mul_self (by linarith), ← hU, ← hV]
  refine (pow_le_pow_left₀ (norm_nonneg _ G) h1 2).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
