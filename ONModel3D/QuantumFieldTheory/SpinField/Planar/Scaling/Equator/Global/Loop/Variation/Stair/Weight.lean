module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic bound for a sum along a slanted column

A nonnegative table decreases in its first index and has bounded sums
along every staircase of slope two. In each dyadic block the slanted sum
is compared with an average over staircases. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open Finset

namespace Weight

variable {f : ℕ → ℤ → ℝ} {d₀ : ℕ} {C : ℝ}

theorem shifted_le {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) {s L : ℕ} (hs : s ≤ L) (N : ℕ) :
    ∑ j ∈ range N, G (s+j) ≤ ∑ k ∈ range (L+N), G k := by
  have h := sum_range_add G s N
  have hm : ∑ k ∈ range (s+N), G k ≤ ∑ k ∈ range (L+N), G k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => hG k
  have hn : 0 ≤ ∑ k ∈ range s, G k := sum_nonneg fun k _ => hG k
  linarith

/-- One dyadic block costs a fixed constant. -/
theorem block (hC : 0 ≤ C) (hp : ∀ j m, 0 ≤ f j m) (hm : ∀ m, Antitone (fun j => f j m))
    (h : ∀ (q : ℤ) (n : ℕ), ∑ s ∈ range n, f (2*s+d₀) (q+s) ≤ C)
    {N : ℕ} (hN : 2*d₀ ≤ N) (q : ℤ) :
    ∑ j ∈ range N, f (N+j) (q-(N+j : ℕ)) ≤ 5*C := by
  set L := N/4+1 with hL
  have hl : (0:ℝ) < L := by positivity
  have hsize : (N:ℝ) ≤ 4*L := by
    have : N ≤ 4*L := by omega
    exact_mod_cast this
  have hmain : (L:ℝ) * ∑ j ∈ range N, f (N+j) (q-(N+j : ℕ)) ≤ ((L+N : ℕ):ℝ) * C := by
    calc
      (L:ℝ) * ∑ j ∈ range N, f (N+j) (q-(N+j : ℕ))
          = ∑ s ∈ range L, ∑ j ∈ range N, f (N+j) (q-(N+j : ℕ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ range L, ∑ j ∈ range N, f (2*s+d₀) ((q-N-(s+j : ℕ))+s) := by
        refine sum_le_sum fun s hs => sum_le_sum fun j _ => ?_
        have hs' := mem_range.mp hs
        have he : (q-N-(s+j : ℕ))+(s:ℤ) = q-(N+j : ℕ) := by push_cast; ring
        rw [he]
        exact hm _ (show 2*s+d₀ ≤ N+j by omega)
      _ ≤ ∑ s ∈ range L, ∑ k ∈ range (L+N), f (2*s+d₀) ((q-N-(k:ℕ))+s) :=
        sum_le_sum fun s hs => shifted_le (G := fun k => f (2*s+d₀) ((q-N-(k:ℕ))+s))
          (fun _ => hp _ _) (mem_range.mp hs).le N
      _ = ∑ k ∈ range (L+N), ∑ s ∈ range L, f (2*s+d₀) ((q-N-(k:ℕ))+s) := sum_comm
      _ ≤ ∑ _k ∈ range (L+N), C := sum_le_sum fun k _ => h _ _
      _ = ((L+N : ℕ):ℝ) * C := by rw [sum_const, card_range, nsmul_eq_mul]
  refine le_of_mul_le_mul_left (hmain.trans ?_) hl
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsize hC]

theorem dyadic (hC : 0 ≤ C) (hp : ∀ j m, 0 ≤ f j m) (hu : ∀ j m, f j m ≤ C)
    (hm : ∀ m, Antitone (fun j => f j m))
    (h : ∀ (q : ℤ) (n : ℕ), ∑ s ∈ range n, f (2*s+d₀) (q+s) ≤ C) (q : ℤ) (i : ℕ) :
    ∑ j ∈ range ((2*d₀+1)*2^i), f j (q-j) ≤ (2*d₀+1)*C+5*C*i := by
  induction i with
  | zero =>
    calc
      _ ≤ ∑ _j ∈ range ((2*d₀+1)*2^0), C := sum_le_sum fun j _ => hu _ _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  | succ i hi =>
    have hN : 2*d₀ ≤ (2*d₀+1)*2^i :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have he : (2*d₀+1)*2^(i+1) = (2*d₀+1)*2^i+(2*d₀+1)*2^i := by ring
    rw [he, sum_range_add]
    have hb := block hC hp hm h hN q
    push_cast at hb hi ⊢
    linarith

end Weight

/-- Bounded sums along all staircases give a logarithmic bound on every
slanted column. -/
theorem weight (f : ℕ → ℤ → ℝ) (d₀ : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hp : ∀ j m, 0 ≤ f j m) (hu : ∀ j m, f j m ≤ C)
    (hm : ∀ m, Antitone (fun j => f j m))
    (h : ∀ (q : ℤ) (n : ℕ), ∑ s ∈ range n, f (2*s+d₀) (q+s) ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℤ) (J : ℕ),
      ∑ j ∈ range (J+1), f j (q-j) ≤ K*(1+Real.log ((J:ℝ)+1)) := by
  refine ⟨(2*d₀+1)*C+10*C, by positivity, fun q J => ?_⟩
  set i := Nat.log 2 (J+1) with hi
  have hJ : J+1 ≤ (2*d₀+1)*2^(i+1) :=
    (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hs : ∑ j ∈ range (J+1), f j (q-j) ≤ ∑ j ∈ range ((2*d₀+1)*2^(i+1)), f j (q-j) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hJ) fun _ _ _ => hp _ _
  have hd := Weight.dyadic hC hp hu hm h q (i+1)
  have hl : (i:ℝ) * Real.log 2 ≤ Real.log ((J:ℝ)+1) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero J)
  have h₂ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hi₀ : (0:ℝ) ≤ i := by positivity
  have hq : (i:ℝ) ≤ 2*Real.log ((J:ℝ)+1) := by nlinarith
  have hg : 0 ≤ Real.log ((J:ℝ)+1) := by linarith
  have hc : 5*C*(i:ℝ) ≤ 10*C*Real.log ((J:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hq hC]
  have ha : 0 ≤ (2*(d₀:ℝ)+1)*C*Real.log ((J:ℝ)+1) := by positivity
  push_cast at hd
  nlinarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
