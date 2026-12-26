module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Series
import Mathlib.Tactic.Positivity

/-! A single value of the positive series at 2 exp(1) controls both its value
and derivative on the unit interval, and also both truncation errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set Real

local notation "U" => Set.Icc (0 : ℝ) 1

theorem series_bound {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hn : ∀ n, 0 ≤ f n) (hp : ∀ n, f n * exp n ≤ g n) :
    a ≤ b ∧ ∀ K : ℕ, |a - ∑ n ∈ Finset.range (K+1), f n| ≤ b * exp (-K) := by
  have hc (n : ℕ) : f n ≤ g n :=
    (le_mul_of_one_le_right (hn n) (one_le_exp (Nat.cast_nonneg _))).trans (hp n)
  refine ⟨hasSum_le hc hf hg, fun K => ?_⟩
  have hs := (hasSum_nat_add_iff' (K+1)).mpr hf
  have ht := (hasSum_nat_add_iff' (K+1)).mpr hg
  rw [abs_of_nonneg (hs.nonneg fun _ => hn _), exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine (hasSum_le (fun n => ?_) (hs.mul_right (exp K)) ht).trans
    (sub_le_self _ (Finset.sum_nonneg fun i _ => (hn i).trans (hc i)))
  exact (mul_le_mul_of_nonneg_left (exp_monotone (by exact_mod_cast (show K ≤ n+(K+1) by omega)))
    (hn _)).trans (hp _)

namespace Expansion

variable {a : ℕ → ℝ} {A A' : ℝ → ℝ} {M : ℝ}

theorem test (h : Expansion a A A') (hs : HasSum (fun n => a n * (2 * exp 1) ^ n) M)
    {x : ℝ} (hx : x ∈ U) :
    A x ≤ M ∧ A' x ≤ M ∧ ∀ K, |A x - low a K x| ≤ M * exp (-K) ∧
      |A' x - lowSlope a K x| ≤ M * exp (-K) := by
  have ht (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have he (n : ℕ) : a n * (2 * exp 1) ^ n = a n * 2 ^ n * exp n := by
    rw [mul_pow, ← exp_natCast_mul, mul_one, mul_assoc]
  have hu := series_bound (h.value _ hx) hs
    (fun i => mul_nonneg (h.pos _) (pow_nonneg hx.1 _)) fun n => by
      rw [he n]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_one₀ hx.1 hx.2).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (h.pos n))
        (exp_pos _).le
  have hv := series_bound (h.slope _ hx) hs
    (fun i => mul_nonneg (mul_nonneg (h.pos i) (Nat.cast_nonneg _)) (pow_nonneg hx.1 _)) fun n => by
      rw [he n, mul_assoc (a n) (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (Nat.cast_nonneg n) (pow_le_one₀ hx.1 hx.2)).trans (ht n)) (h.pos n))
        (exp_pos _).le
  exact ⟨hu.1,hv.1,fun K => by rw [low_eq, lowSlope_eq]; exact ⟨hu.2 K,hv.2 K⟩⟩

theorem approx (h : Expansion a A A') (hs : HasSum (fun n => a n * (2 * exp 1) ^ n) M)
    (K : ℕ) : Approx K (M * exp (-K)) A A' :=
  ⟨sectionPoly a K, low_degree a K, fun _ hx => (h.test hs hx).2.2 K⟩

theorem bounded (h : Expansion a A A') (hs : HasSum (fun n => a n * (2 * exp 1) ^ n) M)
    (h0 : a 0 = 1) {x : ℝ} (hx : x ∈ U) : 1 ≤ A x ∧ A x ≤ M ∧ |A' x| ≤ M := by
  have hl := le_hasSum (h.value x hx) 0 fun i _ => mul_nonneg (h.pos i) (pow_nonneg hx.1 _)
  have hp := (h.slope x hx).nonneg fun i =>
    mul_nonneg (mul_nonneg (h.pos i) (Nat.cast_nonneg _)) (pow_nonneg hx.1 _)
  rw [h0, pow_zero, one_mul] at hl
  rw [abs_of_nonneg hp]
  exact ⟨hl,(h.test hs hx).1,(h.test hs hx).2.1⟩

end Expansion

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
