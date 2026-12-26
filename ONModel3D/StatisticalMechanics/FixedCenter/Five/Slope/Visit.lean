module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Shift
import Mathlib.Tactic.Positivity

/-! The endpoint mass of the discarded series is bounded by the conditional
mean number of visits above the cutoff. At cutoff zero this controls the
whole increase, including for a small four-axis total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Real Set
open Angular (tail visits)
open Split (plus)

local notation "U" => Set.Icc (0 : ℝ) 1

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E) (t : E → ℝ)
  {w : V → ℝ}

theorem countTail_eq (w : V → ℝ) (K : ℕ) (r : ℝ) :
    countTail (S.coeffs t w) K r =
      S.num t w r * tail S.u S.v S.J t (line S.d w S.i r) S.i K := by
  rw [num, part, tail, mul_assoc, mul_div_cancel₀ _ (Angular.Z_pos S.net _ _).ne',
    countTail, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [line, Angular.coeff_update, Function.update_self, Nat.cast_lt]
  split_ifs
  · rw [coeffs, series, mul_pow]
    ring
  · rw [mul_zero]

theorem countTail_le (hw : w ∈ Icc 0 S.d) (K : ℕ) (r : ℝ) (hr : r ∈ U) :
    countTail (S.coeffs t w) K r ≤
      majorant S.D ^ 3 * (tail S.u S.v S.J t (line S.d w S.i r) S.i K * S.shifted t w r) := by
  have h1 := (S.den_bound hw hr).2.1
  have h2 := (S.plain_bound hw hr).1
  have h3 : S.den w r ≤ majorant S.D ^ 3 * S.plain w r := by
    rw [show majorant S.D ^ 3 = majorant S.D * majorant S.D ^ 2 by ring, mul_assoc]
    exact h1.trans (le_mul_of_one_le_right (zero_le_one.trans (majorant_ge _)) h2)
  have he : S.num t w r = S.ratioShift t w r * S.den w r :=
    (div_mul_cancel₀ _ (S.den_pos _ _).ne').symm
  rw [S.countTail_eq, he, S.shifted_eq t hw]
  have h4 := mul_le_mul_of_nonneg_left h3 (S.ratioShift_pos t hw r).le
  refine (mul_le_mul_of_nonneg_right h4
    (Angular.tail_nonneg S.net t (S.nonneg hw hr) S.i K)).trans_eq ?_
  ring

theorem high_nonneg (hw : w ∈ Icc 0 S.d) (K : ℕ) :
    0 ≤ high S.u S.v S.J t S.d w S.i K :=
  integral_unit_nonneg fun _ hr =>
    mul_nonneg (Angular.tail_nonneg S.net t (S.nonneg hw hr) _ _)
      (density_pos S.box (Split.plus_weight _ _ S.net.strength _ _) hw S.i hr).le

theorem num_high (hw : w ∈ Icc 0 S.d) (K : ℕ) :
    S.num t w 1 - low (S.coeffs t w) K 1 ≤
      ceiling S.D * high S.u S.v S.J t S.d w S.i K := by
  have h1 := (Angular.continuous_tail S.net t S.i K).comp (line_cont S.d w S.i)
  have h2 : Continuous (S.shifted t w) :=
    density_cont _ (Split.plus_weight _ _ S.net.strength _ _) _ _
  have h3 := (S.num_expansion t hw).endpoint K
    ((h1.mul h2).const_mul (majorant S.D ^ 3)).continuousOn (S.countTail_le t hw K)
  rw [integral_const_mul, ← mul_assoc] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right
    (ceiling_ge (by norm_num) (by decide)) (S.high_nonneg t hw K))

theorem shifted_cut (hw : w ∈ Icc 0 S.d) {K : ℕ} (hk : S.D ^ 2 / 2 ≤ K) :
    Cut (S.ratioShift t w) (S.rateShift t w) (S.ratioLow t w K) (S.rateLow t w K)
      (ceiling S.D * high S.u S.v S.J t S.d w S.i K) :=
  expansion_cut (S.num_expansion t hw) (S.regular_scaled t hw _) (S.den_regular hw)
    (S.grad_cont _ _).continuousOn (fun _ hr => (S.den_bound hw hr).1)
    (fun _ hr => (S.grad_le hw hr).trans hk) (fun _ _ => S.num_pos t hw _)
    (S.rateShift_nonneg t hw) (S.num_high t hw K)

theorem tail_zero (w : V → ℝ) :
    tail S.u S.v S.J t w S.i 0 = visits S.u S.v S.J t w S.i := by
  rw [tail, div_eq_iff (Angular.Z_pos S.net _ _).ne',
    ← (Angular.hasSum_count S.net t w S.i).tsum_eq]
  refine tsum_congr fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact ite_eq_left (by positivity)

theorem full_increase (hw : w ∈ Icc 0 S.d) :
    S.ratioShift t w 1 - S.ratioShift t w 0 ≤ ceiling S.D *
      look S.d (plus S.u S.v S.J t S.d) w S.i (fun x => visits S.u S.v S.J t x S.i) := by
  have ht := S.num_high t hw 0
  have h0 : low (S.coeffs t w) 0 1 = S.num t w 0 := by
    rw [(S.num_expansion t hw).at_zero]
    simp [low_eq]
  simp only [h0, high, Nat.cast_zero, S.tail_zero] at ht
  rw [ratioShift, quotient, quotient, S.den_zero, div_one]
  exact (sub_le_sub (div_le_self (S.num_pos t hw _).le
    (S.den_bound hw (right_mem_Icc.mpr zero_le_one)).1) le_rfl).trans ht

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
