module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform moment and defect estimates of the packed source from the
finitely many scalar rays through the same degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries Thread

variable {Ω : Type} {s : Finset Ω} {q : Ω → ℝ} {z : Ω → Chain Form}
    {n m k d : ℕ} {a M : ℝ}

theorem rows_of_samples (hq : ∀ x ∈ s, 0 ≤ q x) (ha : 0 < a)
    (hr : ∀ x ∈ s, Regular (z x) n)
    (hs : ∀ j ∈ range (m+1),
      Rows s q (fun x => mapChain (sample (j:ℝ)) (z x)) realNorm n m 1 d M) (k : ℕ) :
    Rows s q (fun x => mapChain (pack a) (z x)) (testNorm k a) n m a⁻¹ d
      (interpolationCost m k ^ d * ((m+1:ℝ)^(d+1) * M)) := by
  intro i hi
  have h₀ := zero_le_one.trans (interpolationCost_one m k)
  let Y (x : Ω) (j : ℕ) := (mapChain (sample (j:ℝ)) (z x)).row realNorm m 1 i
  have ht := sum_moment hq nonempty_range_add_one Y
    (fun x _ j _ => Chain.row_nonneg _ _ _ _ _) (fun j hj => hs j hj i hi)
  rw [card_range, Nat.cast_add, Nat.cast_one] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg h₀ _))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Chain.row_nonneg _ _ _ _ _)
    ((hr x hx).row_cost ha m k hi) d) (hq x hx)

theorem loss_of_samples (hq : ∀ x ∈ s, 0 ≤ q x) (ha : 0 < a)
    (hr : ∀ x ∈ s, Regular (z x) n)
    (hs : ∀ j ∈ range (m+1), ∀ i < n, ∑ x ∈ s, q x *
      radius realNorm m 1 ((mapChain (sample (j:ℝ)) (z x)).defect i) ≤ M)
    (k : ℕ) {i : ℕ} (hi : i < n) :
    ∑ x ∈ s, q x * radius (testNorm k a) m a⁻¹ ((mapChain (pack a) (z x)).defect i) ≤
      interpolationCost m k * ((m+1:ℝ) * M) := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    ((hr x hx).defect_cost ha m k hi) (hq x hx)).trans ?_
  simp only [mul_left_comm (q _) (interpolationCost m k), ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (interpolationCost_one m k))
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun j hj => hs j hj i hi).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
