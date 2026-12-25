module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The denominator of reconnect/power.md (4) in a form without division. If the
ratios of consecutive values change by at most `δ`, and `8 m ^ 2 δ ≤ 1`, then no
value for at most `m` dipoles is below one half. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {C : Type} [DecidableEq C] {u : Finset C → ℝ} {δ : ℝ} {m : ℕ}

private theorem half_le {δ : ℝ} (hδ : 0 ≤ δ) (hm : 8 * (m : ℝ) ^ 2 * δ ≤ 1) {n : ℕ} (hn : n ≤ m) :
    1 / 2 ≤ (1 - 4 * δ * m) ^ n ∧ 0 ≤ 1 - 4 * δ * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · obtain rfl : n = 0 := by omega
    norm_num
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hs : 4 * δ * m ≤ 1 / 2 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr h1)]
  refine ⟨?_, by linarith⟩
  have hb := one_add_mul_le_pow (a := -(4 * δ * m)) (by linarith) n
  have hq : (n : ℝ) * (4 * δ * m) ≤ m * (4 * δ * m) :=
    mul_le_mul_of_nonneg_right hn' (by positivity)
  rw [← sub_eq_add_neg] at hb
  nlinarith

theorem lower (hδ : 0 ≤ δ) (hm : 8 * (m : ℝ) ^ 2 * δ ≤ 1) (h0 : u ∅ = 1)
    (h1 : ∀ c, u {c} = 1) (hu : ∀ S, 0 ≤ u S)
    (h : ∀ S c d, c ∉ S → d ∉ S → c ≠ d → S.card + 1 ≤ m →
      u (insert c S) * u (insert d S) ≤ u S * u (insert c (insert d S)) + δ)
    (S : Finset C) (hS : S.card ≤ m) : 1 / 2 ≤ u S := by
  let q := 1 - 4 * δ * m
  suffices H : ∀ n, ∀ S : Finset C, S.card = n → n ≤ m → q ^ n ≤ u S ∧
      ∀ c, c ∉ S → (1 - 4 * δ * n) * u S ≤ u (insert c S) from
    (half_le hδ hm hS).1.trans (H _ S rfl hS).1
  intro n
  induction n with
  | zero =>
    intro S hc _
    obtain rfl := Finset.card_eq_zero.mp hc
    refine ⟨by simp [h0], fun c _ => ?_⟩
    simp [h0, h1]
  | succ n ih =>
    intro S hc hn
    obtain ⟨d, S, hd, rfl, hk⟩ := Finset.card_eq_succ.mp hc
    obtain ⟨hl, hr⟩ := ih S hk (by omega)
    have hp := hr d hd
    have hq : 0 ≤ q := (half_le hδ hm hn).2
    have hsmall : q ≤ 1 - 4 * δ * n := by
      have : (n : ℝ) ≤ m := by exact_mod_cast (Nat.le_succ n).trans hn
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * δ by positivity)
      simp only [q]
      linarith
    have hv : q ^ (n + 1) ≤ u (insert d S) := by
      rw [pow_succ']
      exact (mul_le_mul hsmall hl (pow_nonneg hq n) (hq.trans hsmall)).trans hp
    refine ⟨hv, fun c hcd => ?_⟩
    rw [Finset.mem_insert, not_or] at hcd
    have hs : 1 / 2 ≤ u S := (half_le hδ hm (by omega)).1.trans hl
    have ht : 1 / 2 ≤ u (insert d S) := (half_le hδ hm hn).1.trans hv
    have hx := h S c d hcd.2 hd hcd.1 (by omega)
    have hy := mul_le_mul_of_nonneg_right (hr c hcd.2) (hu (insert d S))
    push_cast
    have hz : 0 ≤ u S * (u (insert c (insert d S)) - (1 - 4 * δ * (n + 1)) * u (insert d S)) := by
      have : 1 / 2 * (1 / 2) ≤ u S * u (insert d S) := mul_le_mul hs ht (by norm_num) (hu S)
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * δ by positivity)]
    have := nonneg_of_mul_nonneg_right hz (by linarith)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
