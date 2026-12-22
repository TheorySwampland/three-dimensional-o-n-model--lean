module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The step bound is sublinear in the outer radius, uniformly over all
admissible schedules. This is the small overshoot used at the first crossing
in `growth/height.md` (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget Filter
open scoped Topology

variable {δ η : ℝ} {k₀ k J N : ℕ} {X : ℕ → ℝ} {L : List Segment}

theorem U_div_le (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hsmall : 24 * (δ + 1 / (k₀ : ℝ)^2) < 1 / 8) :
    U δ k₀ L / 2^N ≤ (2 / 3 : ℝ)^N := by
  have hn : (longCount L : ℝ) + shortCount L ≤ N := by
    exact_mod_cast (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ hk)
      (Nat.le_mul_of_pos_left _ hk₀)) hL.length_le)
  have h₀ : 0 ≤ 1 / (k₀ : ℝ)^2 := by positivity
  have h₁ : 12 * δ ≤ 1 / 4 := by linarith only [hsmall, h₀]
  have h₂ : 12 / (k₀ : ℝ)^2 ≤ 1 / 4 := by
    rw [← mul_one_div]
    linarith only [hsmall, hδ]
  have h₃ := add_le_add (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (longCount L)))
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (shortCount L)))
  have h₄ : Real.exp (1 / 4) ≤ 4 / 3 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).trans_eq (by norm_num)
  calc
    _ ≤ Real.exp ((1 / 4) * N) / 2^N :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hn, h₃])) (by positivity)
    _ = (Real.exp (1 / 4) / 2)^N := by rw [Real.exp_mul_natCast, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [h₄]) _

theorem U_lt (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hsmall : 24 * (δ + 1 / (k₀ : ℝ)^2) < 1 / 8)
    (hN : 6 ≤ N) : U δ k₀ L < 2^N / 8 := by
  have h : (2 / 3 : ℝ)^N ≤ (2 / 3 : ℝ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  have hu := (U_div_le hL hδ hk₀ hk hsmall).trans_lt (h.trans_lt
    (by norm_num : (2 / 3 : ℝ)^6 < 1 / 8))
  exact ((div_lt_iff₀ (by positivity)).mp hu).trans_eq (by ring)

theorem tendsto_U_div {L : ℕ → List Segment}
    (hL : ∀ᶠ n in atTop, Admissible X η k₀ k J n (L n)) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hsmall : 24 * (δ + 1 / (k₀ : ℝ)^2) < 1 / 8) :
    Tendsto (fun n => U δ k₀ (L n) / 2^n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (U_pos _ _ _).le (by positivity))
    ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num))
  filter_upwards [hL] with n hn using U_div_le hn hδ hk₀ hk hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
