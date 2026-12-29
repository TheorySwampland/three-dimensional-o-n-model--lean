module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tensor.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tensor.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Tensor Cauchy–Schwarz for finite operator tables -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

private theorem le_of_dyadic_bound {x y K : ℝ} (hy : 0 ≤ y)
    (h : ∀ k : ℕ, x ^ (2 * 2 ^ k) ≤ K * y ^ (2 * 2 ^ k)) : x ≤ y := by
  by_contra! hxy
  have hyp : 0 < y := by
    by_contra! hle
    have hzero : y = 0 := le_antisymm hle hy
    have hf := h 0
    simp only [pow_zero, mul_one, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hf
    exact (pow_pos (hy.trans_lt hxy) 2).not_ge hf
  have hr : 1 < x / y := (lt_div_iff₀ hyp).2 (by simpa using hxy)
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop K)).exists
  have hnk : n ≤ 2 * 2 ^ n := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hrat : (x / y) ^ (2 * 2 ^ n) ≤ K := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hyp _)).2 (h n)
  exact hn.not_ge ((pow_le_pow_right₀ hr.le hnk).trans hrat)

/-- The squared operator norm of a tensor sum is bounded by the product
of the two operator norms formed by pairing each family with its conjugate. -/
theorem tensor_cauchy {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) :
    ‖∑ a, M a ⊗ₖ N a‖ ^ 2 ≤
      ‖∑ a, M a ⊗ₖ (M a).map (starRingEnd ℂ)‖ *
        ‖∑ a, N a ⊗ₖ (N a).map (starRingEnd ℂ)‖ := by
  let A := tensorSum M N
  let B := tensorSum M (fun a => (M a).map (starRingEnd ℂ))
  let C := tensorSum N (fun a => (N a).map (starRingEnd ℂ))
  let K := (Fintype.card (I × I) : ℝ) * (Fintype.card (J × J) : ℝ)
  change ‖A‖ ^ 2 ≤ ‖B‖ * ‖C‖
  apply le_of_dyadic_bound (K := K) (mul_nonneg (norm_nonneg B) (norm_nonneg C))
  intro k
  obtain ⟨hA, _⟩ := gram_trace_bounds A k
  obtain ⟨_, hB⟩ := gram_trace_bounds B k
  obtain ⟨hC, hC'⟩ := gram_trace_bounds C k
  calc
    (‖A‖ ^ 2) ^ (2 * 2 ^ k) = ((‖A‖ ^ 2) ^ (2 ^ k)) ^ 2 := by
      rw [Nat.mul_comm 2 (2 ^ k), pow_mul]
    _ ≤ ‖((Aᴴ * A) ^ (2 ^ k)).trace‖ ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) (hA.trans (Complex.re_le_norm _)) _
    _ ≤ ((Bᴴ * B) ^ (2 ^ k)).trace.re * ((Cᴴ * C) ^ (2 ^ k)).trace.re :=
      trace_gram_cauchy k M N
    _ ≤ ((Fintype.card (I × I) : ℝ) * (‖B‖ ^ 2) ^ (2 ^ k)) *
        ((Fintype.card (J × J) : ℝ) * (‖C‖ ^ 2) ^ (2 ^ k)) :=
      mul_le_mul hB hC' ((pow_nonneg (sq_nonneg _) _).trans hC)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg _) _))
    _ = K * (‖B‖ * ‖C‖) ^ (2 * 2 ^ k) := by
      dsimp only [K]
      rw [mul_pow ‖B‖ ‖C‖, pow_mul ‖B‖, pow_mul ‖C‖]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
