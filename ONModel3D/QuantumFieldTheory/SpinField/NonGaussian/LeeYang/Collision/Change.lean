module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Double
public import Mathlib.Data.Nat.Choose.Sum

/-! Charge each lost label just once across the two copies used to pair the approximants. The number of positive and negative labels in a summand may be unequal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

variable {x y : ℕ → ℝ} {s e : ℝ}

structure Comparison (x y : ℕ → ℝ) (s e : ℝ) : Prop where
  mass : 0 ≤ s
  cost : 0 ≤ e
  lower : ∀ n, 0 ≤ y n
  mono : ∀ n, y n ≤ x n
  upper : ∀ n, x n ≤ s^n
  loss : ∀ n, s * (x n-y n) ≤ (n:ℝ)*s^n*e

theorem Comparison.pair (h : Comparison x y s e) (m n : ℕ) :
    s * (x m * x n - y m * y n) ≤ ((m:ℝ)+n)*s^(m+n)*e := by
  have hs := h.mass
  have he := h.cost
  have h₁ := mul_le_mul (h.loss m) (h.upper n) ((h.lower n).trans (h.mono n))
    (by positivity)
  have h₂ := mul_le_mul (h.loss n) ((h.mono m).trans (h.upper m)) (h.lower m)
    (by positivity)
  rw [pow_add]
  linarith only [h₁,h₂]

theorem Comparison.double (h : Comparison x y s e) (n : ℕ) :
    s * (Collision.double x n - Collision.double y n) ≤ (n:ℝ)*s^n*e := by
  rw [Collision.double,Collision.double,← sub_div,← mul_div_assoc,div_le_iff₀ (by positivity),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  have he : (2:ℝ)^n = ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht := h.pair i (n-i)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← Nat.cast_add,Nat.add_sub_of_le hi'] at ht
  rw [← mul_sub,mul_left_comm,mul_comm _ (↑(n.choose i):ℝ)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
