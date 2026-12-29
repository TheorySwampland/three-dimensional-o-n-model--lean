module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removal of the finite angular resolution

The relative error of the amplitude is geometric in the number of digits,
while the logarithm of the dimension is linear. All errors therefore vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open Filter Real
open scoped Topology

theorem half_limit (r : ℝ) : Tendsto (fun k : ℕ => r * (1/2:ℝ)^k) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).const_mul r
  rwa [mul_zero] at h

theorem defect_limit (r : ℝ) :
    Tendsto (fun k : ℕ => exp (r * (1/2:ℝ)^k) - 1) atTop (𝓝 0) := by
  have h := ((continuous_exp.tendsto 0).comp (half_limit r)).sub_const 1
  rw [exp_zero,sub_self] at h
  exact h

theorem defect_log (r : ℝ) (N : ℕ) :
    Tendsto (fun k : ℕ => 4 * (exp (r * (1/2:ℝ)^k) - 1)^2 * log ((2:ℝ)^(N*k))) atTop (𝓝 0) := by
  have hl : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have ht : Tendsto (fun k : ℕ => 16 * r^2 * N * log 2 * ((k:ℝ) * (1/2:ℝ)^k)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul (16 * r^2 * N * log 2)
    rwa [mul_zero] at h
  have hs : ∀ᶠ k : ℕ in atTop, |r * (1/2:ℝ)^k| ≤ 1 := by
    have h := (half_limit r).abs
    rw [abs_zero] at h
    exact h.eventually_le_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun k => ?_) (hs.mono fun k hk => ?_)
  · have hn : 0 ≤ log ((2:ℝ)^(N*k)) := by
      rw [log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) hl
    positivity
  have hx : 0 ≤ (1/2:ℝ)^k := by positivity
  have hx' : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : (exp (r * (1/2:ℝ)^k) - 1)^2 ≤ 4 * r^2 * (1/2:ℝ)^k := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le hk) 2
    rw [sq_abs,mul_pow,sq_abs,mul_pow] at h
    have hq : ((1/2:ℝ)^k)^2 ≤ (1/2:ℝ)^k := by
      rw [sq]
      exact mul_le_of_le_one_left hx hx'
    have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg r)
    linarith only [h,hm]
  have hN : 0 ≤ (N:ℝ) * k * log 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right he hN
  rw [log_pow]
  push_cast
  linarith only [hm]

theorem level_limit (r V I : ℝ) (N : ℕ) (E : ℝ) :
    Tendsto (fun k : ℕ => 9 * V * min 1 (I + 2*(exp (r * (1/2:ℝ)^k) - 1)) + 17 * exp (-V) +
      4 * (exp (r * (1/2:ℝ)^k) - 1)^2 * log ((2:ℝ)^(N*k)) + 16 * E) atTop
        (𝓝 (9 * V * min 1 I + 17 * exp (-V) + 16 * E)) := by
  have hd := ((defect_limit r).const_mul 2).const_add I
  rw [mul_zero,add_zero] at hd
  have hm := (((tendsto_const_nhds (x := (1:ℝ))).min hd).const_mul (9*V)).add_const (17 * exp (-V))
  have h := (hm.add (defect_log r N)).add_const (16 * E)
  rw [add_zero] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
