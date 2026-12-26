module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Frame
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Smallness margins on the positive field and the anisotropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Filter
open scoped Topology

variable {N : ℕ+} {u h s : ℝ}

theorem rise_and_gain (N : ℕ+) : ∀ᶠ u in 𝓝[>] (0 : ℝ),
    steep N u * (375 * |Real.log u|) ≤ u ^ 4 / 8 ∧
    4 * (N : ℕ) ^ 2 * goal u < u ^ 4 / 4 * u ^ 4 := by
  have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num :
    (0 : ℝ) < 0.00005)).abs.const_mul (750 * ((N : ℕ) : ℝ) ^ 2)
  have h2 := (Five.Schedule.pow_zero (by norm_num : (0 : ℝ) < 0.0001)).const_mul
    (4 * ((N : ℕ) : ℝ) ^ 2)
  simp only [abs_zero, mul_zero] at h1 h2
  filter_upwards [self_mem_nhdsWithin,
    h1.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
    h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with u hu h1' h2'
  change 0 < u at hu
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)] at h1'
  have he : Real.sqrt (goal u) = u ^ 4 * u ^ (0.00005 : ℝ) := by
    rw [goal, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_natCast, ← Real.rpow_add hu]
    norm_num
  have he' : goal u = u ^ 8 * u ^ (0.0001 : ℝ) := by
    rw [goal, ← Real.rpow_natCast, ← Real.rpow_add hu]
    norm_num
  constructor
  · rw [steep, he]
    linarith only [mul_le_mul_of_nonneg_right h1' (pow_pos hu 4).le]
  · rw [he']
    linarith only [mul_lt_mul_of_pos_right h2' (pow_pos hu 8)]

theorem field_small {L : ℝ} (hu : 0 < u) (huL : L * u ≤ 1 / 4) :
    L * (u ^ 375) ^ (1 / 125 : ℝ) ≤ u ^ 2 / 4 := by
  have he : (u ^ 375) ^ (1 / 125 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right huL (sq_nonneg u)]

theorem anisotropy_small {A m M : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hum : u ≤ m)
    (hA : 0 ≤ A) (huA : A * u ≤ 1 / 128) (hs : s ∈ Set.Icc 0 (u ^ (Q - 4)))
    (hh : 0 ≤ h) (hl : m * h ≤ M) (hp : h * M ≤ u ^ Q) :
    A * (s ^ (1 / 3 : ℝ) + h ^ 2) + u ^ 4 / 64 ≤ u ^ 4 / 32 := by
  have h1 : s ^ (1 / 3 : ℝ) ≤ u ^ 5 := by
    refine (Real.rpow_le_rpow hs.1 hs.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans ?_
    rw [← Real.rpow_mul hu.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num [Q])
  have h2 : h ^ 2 ≤ u ^ 5 := by
    have h3 : u ^ Q ≤ u ^ 6 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num [Q])
    have hm := (mul_le_mul_of_nonneg_right hum hh).trans hl
    apply le_of_mul_le_mul_left _ hu
    linarith only [mul_le_mul_of_nonneg_left hm hh, hp, h3]
  linarith only [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hA,
    mul_le_mul_of_nonneg_right huA (pow_pos hu 4).le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
