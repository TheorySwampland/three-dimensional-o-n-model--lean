module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Factorial decay of the sine truncation error at the critical logarithmic
scale, ising-ii/prism/sampling.md, lines 46–64 and 102–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter
open scoped Topology

private theorem factorial_le_geometric {m : ℕ} {x : ℝ} (hm : 0 < m)
    (hx : |x / (m : ℝ)| * Real.exp 1 ≤ 1 / 2) :
    |x ^ m / (m.factorial : ℝ)| ≤ (1 / 2 : ℝ) ^ m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp 1 ^ m := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (m : ℝ) hm'.le m
  calc
    _ = |x / (m : ℝ)| ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), abs_div,
        abs_of_pos hm',
        div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hm'.ne')]
    _ ≤ |x / (m : ℝ)| ^ m * Real.exp 1 ^ m :=
      mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hx m

variable {m r : ℕ → ℕ} {a B : ℕ → ℝ}

theorem tendsto_factorial_error (hm : Tendsto m atTop atTop)
    (ha : Tendsto (fun n => a n / (m n : ℝ)) atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun n => (1 + (m n : ℝ))^2 * (C * a n)^(m n) / ((m n).factorial : ℝ))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n => |C * a n / (m n : ℝ)| * Real.exp 1) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, abs_zero, zero_mul] using
      ((ha.const_mul C).abs.mul_const (Real.exp 1))
  have ht : Tendsto (fun n => 4 * ((m n : ℝ)^2 * (1 / 2 : ℝ)^(m n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := 1 / 2)
        (by norm_num) (by norm_num)).comp hm).const_mul 4
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0), hx.eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn h
  have h1 : (1 : ℝ) ≤ m n := by exact_mod_cast hn
  have h2 : (1 + (m n : ℝ)) ^ 2 ≤ 4 * (m n : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (show 1 + (m n : ℝ) ≤ 2 * m n by linarith) 2).trans_eq
      (by ring)
  rw [Function.comp_apply, mul_div_assoc, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul h2 (factorial_le_geometric hn h.le) (abs_nonneg _) (by positivity)

theorem tendsto_index_of_close (hr : Tendsto r atTop atTop)
    (hmr : ∀ᶠ n in atTop, |(m n : ℝ) - (r n : ℝ)| ≤ 1) : Tendsto m atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hmr, hr.eventually (eventually_ge_atTop (b + 1))] with n hn hb
  have he : (r n : ℝ) ≤ (m n : ℝ) + 1 := by linarith only [(abs_le.mp hn).1]
  have : r n ≤ m n + 1 := by exact_mod_cast he
  omega

theorem tendsto_exp_half_div (hr : Tendsto r atTop atTop)
    (hB : Tendsto (fun n => B n - 2 * Real.log (r n : ℝ)) atTop atBot)
    (hmr : ∀ᶠ n in atTop, |(m n : ℝ) - (r n : ℝ)| ≤ 1) :
    Tendsto (fun n => Real.exp (B n / 2) / (m n : ℝ)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => Real.exp (B n / 2) / (r n : ℝ)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp (hB.atBot_div_const (show (0 : ℝ) < 2 by norm_num))).congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    rw [Function.comp_apply, show (B n - 2 * Real.log (r n : ℝ)) / 2 =
      B n / 2 - Real.log (r n : ℝ) by ring, Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr hn)]
  have hu : Tendsto (fun n => 2 * (Real.exp (B n / 2) / (r n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) ?_
  filter_upwards [hmr, hr.eventually (eventually_ge_atTop 2)] with n hn hrn
  have h2 : (2 : ℝ) ≤ r n := by exact_mod_cast hrn
  have hp : 0 < (m n : ℝ) := by linarith only [h2, (abs_le.mp hn).1]
  have hd : (r n : ℝ) ≤ 2 * (m n : ℝ) := by linarith only [h2, (abs_le.mp hn).1]
  rw [← mul_div_assoc, div_le_div_iff₀ hp (by linarith only [h2] : 0 < (r n : ℝ))]
  exact (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
