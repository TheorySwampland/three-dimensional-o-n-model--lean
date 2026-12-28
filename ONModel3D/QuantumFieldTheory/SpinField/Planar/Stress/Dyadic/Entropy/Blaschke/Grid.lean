module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive integer nodes in a fixed interval

Round the first index and stride upward separately. Allocating half
the available length to the rounding error leaves a separation of
at least half the interval length divided by the number of nodes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke

open Filter Metric
open scoped Topology

/-- The separation estimate includes the denominator of the
half-plane coordinate, so it is invariant under scaling. -/
structure Nodes (N : ℕ) (X : ℝ) (u : ℕ → ℝ) : Prop where
  pos : ∀ i < N, 0 < u i
  apart : ∀ i < N, ∀ j < N, |(i : ℝ) - j| * (u i + u j) ≤ X * |u i - u j|

variable {N n : ℕ} {a b A B X : ℝ} {u : ℕ → ℝ}

theorem Nodes.injective (h : Nodes N X u) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hne : i ≠ j) : u i ≠ u j := by
  intro he
  have h₀ : (i : ℝ) ≠ j := by exact_mod_cast hne
  have hp := mul_pos (abs_pos.mpr (sub_ne_zero.mpr h₀)) (add_pos (h.pos i hi) (h.pos j hj))
  have hx := hp.trans_le (h.apart i hi j hj)
  rw [he, sub_self, abs_zero, mul_zero] at hx
  exact (lt_irrefl _ hx)

private theorem node_bound (hn : 0 < (n : ℝ)) (ha : 0 < a) (hA : 0 < A)
    (hab : a + A ≤ b) (hN : (N : ℝ) ≤ A * n / 2)
    {j : ℕ} (hj : j < N) :
    let k := ⌈a * n⌉₊
    let d := ⌈A * n / (2 * N)⌉₊
    a ≤ ((k + j * d : ℕ) : ℝ) / n ∧ ((k + j * d : ℕ) : ℝ) / n ≤ b := by
  intro k d
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have h₁ : a * n ≤ (k : ℝ) := Nat.le_ceil _
  have h₂ : (k : ℝ) < a * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : (d : ℝ) < A * n / (2 * N) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₄ : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N from hj)
  rw [Nat.cast_add, Nat.cast_mul, le_div_iff₀ hn, div_le_iff₀ hn]
  refine ⟨h₁.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have h₅ : (j : ℝ) * (A * n / (2 * N)) ≤ A * n / 2 := by
    refine (mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ N by linarith only [h₄])
      (by positivity : 0 ≤ A * n / (2 * N))).trans_eq ?_
    field_simp
  linarith only [h₂, h₄, h₅, hN, mul_le_mul_of_nonneg_right hab hn.le,
    mul_le_mul_of_nonneg_left h₃.le (Nat.cast_nonneg j)]

/-- Select any admissible number of samples. The case of zero nodes
is included so very small interpolation exponents need no separate rule. -/
theorem grid (hA : 0 < A) (ha : A ≤ a) (hab : a + A ≤ b) (hb : b ≤ B)
    (hn : 0 < n) (hN : (N : ℝ) ≤ A * n / 2) :
    ∃ u : ℕ → ℝ, Nodes N (4 * B / A * N) u ∧
      (∀ i < N, a ≤ u i ∧ u i ≤ b) ∧
      (∀ i < N, ∃ j : ℕ, u i = (j : ℝ) / n) := by
  let k := ⌈a * n⌉₊
  let d := ⌈A * n / (2 * N)⌉₊
  let u (i : ℕ) := ((k + i * d : ℕ) : ℝ) / n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha' := hA.trans_le ha
  have hB := (add_pos ha' hA).trans_le (hab.trans hb)
  have hu (i : ℕ) (hi : i < N) : a ≤ u i ∧ u i ≤ b :=
    node_bound hn' ha' hA hab hN hi
  refine ⟨u, ⟨fun i hi => ha'.trans_le (hu i hi).1, ?_⟩, hu, fun i _ => ⟨k + i * d, rfl⟩⟩
  intro i hi j hj
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hd : A * n / (2 * N) ≤ (d : ℝ) := Nat.le_ceil _
  have ht : 2 * B ≤ 4 * B / A * N * ((d : ℝ) / n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hd hn'.le) (by positivity : 0 ≤ 4 * B / A * N))
    exact le_of_eq (by field_simp; norm_num)
  have hs : u i + u j ≤ 2 * B := by
    linarith only [(hu i hi).2, (hu j hj).2, hb]
  have he : u i - u j = ((i : ℝ) - j) * ((d : ℝ) / n) := by
    simp only [u, Nat.cast_add, Nat.cast_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / n)]
  exact (mul_le_mul_of_nonneg_left (hs.trans ht) (abs_nonneg _)).trans_eq
    (mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke
end
