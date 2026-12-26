module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Class
import Mathlib.Tactic

/-! Exponential size classes above an arbitrary cutoff. The cutoff is
chosen outside the conditional sign model. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Model

open Finset Real

private theorem exp_one_le_four : exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1 / 2))
  rw [Real.exp_neg] at h
  have he : exp (1 / 2) ≤ 2 := by
    have hx := mul_le_mul_of_nonneg_left h (exp_pos (1 / 2)).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at hx
    linarith
  have hp := mul_self_le_mul_self (exp_pos _).le he
  rw [← Real.exp_add] at hp
  norm_num at hp
  exact hp

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (d : Model I V E) {c : I → ℝ}

private theorem small (hc : ∀ i, 0 ≤ c i) (j : I) (s : Finset I)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i ∈ s, d.p i ≤ δ) :
    ∑ i ∈ s, c i * (d.p i * d.q i j) ≤ δ * Real.sqrt (d.quadratic c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.sum_pair_le hc j) hδ)
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ s, δ * (c i * d.q i j)) (sum_le_sum fun i hi => ?_)
    (sum_le_univ_sum_of_nonneg fun i => mul_nonneg hδ (mul_nonneg (hc i) (d.q_nonneg _ _)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (h i hi) (mul_nonneg (hc i) (d.q_nonneg _ _))

private theorem classes (hc : ∀ i, 0 ≤ c i) (j : I) (K : ℝ) (n : ℕ)
    (s : Finset I) (hs : ∀ i ∈ s, d.p i ≤ exp (n - K)) :
    ∑ i ∈ s, c i * (d.p i * d.q i j) ≤
      (exp (-K) + 3 * n * d.p j) * Real.sqrt (d.quadratic c) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, mul_zero, zero_mul, add_zero] at hs ⊢
    exact d.small hc j s (exp_pos _).le hs
  | succ n ih =>
    let t := fun i => d.p i ≤ exp (n - K)
    have hq (i) (hi : i ∈ s.filter fun k => ¬ t k) (k) (hk : k ∈ s.filter fun k => ¬ t k) :
        d.p i ≤ 4 * d.p k := by
      have hl := hs i (mem_filter.mp hi).1
      rw [Nat.cast_succ, add_sub_right_comm, Real.exp_add] at hl
      rw [mul_comm]
      exact hl.trans (mul_le_mul (not_le.mp (mem_filter.mp hk).2).le exp_one_le_four
        (exp_pos _).le (d.p_nonneg k))
    rw [← sum_filter_add_sum_filter_not s t]
    refine (add_le_add (ih _ fun i hi => (mem_filter.mp hi).2)
      (d.sum_class_le hc j _ hq)).trans_eq ?_
    push_cast
    ring

theorem sum_le (hc : ∀ i, 0 ≤ c i) (j : I) {K : ℝ} (hK : 0 ≤ K) :
    ∑ i, c i * (d.p i * d.q i j) ≤
      (exp (-K) + 3 * (K + 1) * d.p j) * Real.sqrt (d.quadratic c) := by
  have hp := d.p_nonneg j
  refine (d.classes hc j K ⌈K⌉₊ univ (fun i _ => (d.p_le_one _).trans
    (one_le_exp (sub_nonneg.mpr (Nat.le_ceil _))))).trans ?_
  gcongr
  exact (Nat.ceil_lt_add_one hK).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Model
